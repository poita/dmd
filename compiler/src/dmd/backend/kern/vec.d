/**
 * Kernel backend: loop vectoriser (128 bits: NEON on AArch64, SSE2 on x86-64).
 *
 * An innermost loop vectorises if it is counted, i = i0 .. n step 1, and does the same to each
 * element: its memory accesses are loads and stores of 4 or 8 bytes at base + size*i (+ a
 * constant), base invariant, and its other work is arithmetic without calls or branches, but for
 * the checks of an index against a length that leave the loop. Values carried from one iteration
 * to the next are integer sums, products of bits, minima and maxima, which are kept in lanes and
 * put together behind the loop, and floating point sums, which are added up lane by lane in the
 * order of the source. The loop becomes
 *
 *     P:  ... jmp C
 *     C:  enough iterations before the end or the first check that fails, and no two streams that
 *         a store is in overlap in part ? VP : S
 *     VP: the invariants in every lane; jmp VH
 *     VH: some iterations at once, while the byte offset has not reached that of nv; then VX
 *     VX: the lanes of the sums put together; jmp S
 *     S:  i = i0 from C, nv from VX; jmp to the scalar loop, which does the rest (at least one iteration)
 *
 * As the scalar loop always runs, its exits are reached only from it, as before, and what is used
 * behind the loop comes from there.
 *
 * Copyright: Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:   $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 */
module dmd.backend.kern.vec;

import dmd.backend.kern.ssa;
import dmd.backend.kern.lower : a64;

nothrow:

private __gshared
{
    Vec!ubyte inLoopB;      // per block: in the loop being looked at
    Vec!ubyte kind;         // per instruction of the loop: K
    Vec!ubyte lane;         // per instruction of the loop: the type of a lane of its vector (K.vec), or log2 of the scale (K.index, K.addr)
    Vec!uint linInv;        // per instruction of the loop: K.lin, K.index, K.addr: what is added to the counter, or none
    Vec!long linBy;         // tryCopies: what the values with linInv go up by
    Vec!uint chainPhi;      // tryCopies: (phi of the loop, phi of U)
    Vec!uint nuse, lastUse; // per instruction: uses in the loop, and the last one
    Vec!uint vmap, vmap2;   // per instruction: its vector value, in the first and the second copy
    Vec!uint chain;         // the blocks of the loop, in order
    Vec!uint order;         // their instructions, in order
    Vec!uint dupOf;         // (value, lane type, vector): values from outside the loop in every lane, made in VP
    Vec!uint addrOf;        // (base, added index, scale, address): the addresses in VH
    Vec!uint bodyMap;       // per instruction of the loop and copy of the body: its vector
    Stream[64] streams;
    uint nstreams;
    Check[16] checks;
    uint nchecks;
    Red[8] reds;
    uint nreds;
}

private struct Stream { uint base, inv; int off; ubyte scale; bool store; }
private struct Check { uint inv, len; int off; }         // the loop leaves where counter + inv is not below len
/// A value carried around the loop: phi, from init to next; op: add, or, xor, and; cmp: a minimum or maximum; fadd: in order
private struct Red { uint phi, init, next; Op op; ubyte ty; uint acc; uint[4] vphi; uint kP, kL; }
private enum K : ubyte { outside, vec, control, lin, index, addr, ordered }

/// Did the last vectorizeLoops() make vector instructions?
__gshared bool vectorised;

/// Vectorises the loops that qualify. Returns whether there was one (the control flow graph is analyzed again)
bool vectorizeLoops()
{
    vectorised = false;
    import core.stdc.stdlib : getenv, atoi;
    __gshared int off = -1, maxCopies = 2, maxUnroll = 4;
    if (off < 0)
    {
        off = getenv("DMD_KERN_NOVEC") !is null;
        if (auto e = getenv("DMD_KERN_VECCOPIES")) maxCopies = atoi(e);
        if (auto e = getenv("DMD_KERN_LOOPCOPIES")) maxUnroll = atoi(e);
    }
    if (off) return false;
    bool any = false;
    const nrpo = rpoList.n;
    foreach (ri; 0 .. nrpo)
    {
        const h = rpoList[ri];
        if (h >= B.n || B[h].loop != h || loopEnd[h] == none) continue;
        if (tryVec(h, maxCopies) || tryCopies(h, maxUnroll)) any = true;
    }
    vectorised = any;
    return any;
}

private bool definedOutside(uint x)
{
    x = resolve(x);
    if (x == none) return false;
    const op = ins[x].op;
    return isVirtual(op) || op == Op.param || !inLoopB[blockOf[x]];
}

/// A loop counted by 1: P: jmp h; h: phis ... latch: if (inc cc n) goto h; with iv = phi(i0, inc), inc = iv + 1
private struct Counted { uint P, latch, kP, kL, n, iv, inc, i0; Cond cc; ubyte cty; }

/// Whether the loop h is counted, in a chain of blocks that only its test and checks leave. Fills chain, inLoopB and order.
private bool counted(uint h, ref Counted L)
{
    /// the instructions of the loop in order: each block's own, then what was hoisted to its end (if-conversion)
    void listBody()
    {
        kind.setLen(ins.n);
        order.n = 0;
        foreach (bi; chain[])
        {
            foreach (v; B[bi].first .. B[bi].last)
                if (blockOf[v] == bi && !(ins[v].fl & Fhoisted)) { kind[v] = K.outside; order.push(v); }
            for (uint hh = B[bi].hoistHead; hh != none; hh = hoistNext[hh]) { kind[hh] = K.outside; order.push(hh); }
        }
    }
    auto hb = &B[h];
    if (hb.npred != 2) return false;
    const P = L.P = preheader[h];
    if (P == none || B[P].term != Term.jmp || B[P].s0 != h) return false;
    inLoopB.setLen(B.n);
    foreach (b; 0 .. B.n) inLoopB[b] = 0;
    // the blocks of the loop: a chain from the header to the one that branches back
    chain.n = 0;
    uint b = h;
    L.latch = none;
    foreach (steps; 0 .. 128)
    {
        auto bb = &B[b];
        if (bb.loop != h || inLoopB[b]) return false;
        if (b != h)
        {
            if (bb.npred != 1) return false;
            for (uint p = bb.phiHead; p != none; p = phiNext[p]) if (ins[p].op == Op.phi && (ins[p].fl & Flive)) return false;
        }
        chain.push(b); inLoopB[b] = 1;
        if (bb.term == Term.br)
        {
            if (bb.s0 == h || bb.s1 == h) { L.latch = b; break; }
            // a check: on in the block that comes next, else out of the loop
            const in0 = B[bb.s0].reach && B[bb.s0].loop == h, in1 = B[bb.s1].reach && B[bb.s1].loop == h;
            if (in0 == in1) return false;
            b = in0 ? bb.s0 : bb.s1;
            continue;
        }
        if (bb.term != Term.jmp || bb.s0 == h) return false;
        b = bb.s0;
    }
    const latch = L.latch;
    if (latch == none || loopEnd[h] - hb.rpo + 1 < chain.n) return false;
    const lb = &B[latch];
    const exitB = lb.s0 == h ? lb.s1 : lb.s0;
    if (inLoopB[exitB]) return false;
    uint k = 0;
    L.kP = L.kL = none;
    for (uint e = hb.predHead; e != none; e = edges[e].next, k++)
    {
        if (edges[e].from == P) L.kP = k;
        else if (edges[e].from == latch) L.kL = k;
    }
    if (L.kP == none || L.kL == none) return false;
    // the test: on while inc < n (or inc != n), which tells the counter
    const c = resolve(lb.cond);
    if (c == none || ins[c].op != Op.cmp || (ins[c].ty != Ty.i64 && ins[c].ty != Ty.i32) || !inLoopB[blockOf[c]]) return false;
    const cty = L.cty = ins[c].ty;
    uint counterOf(uint x, ref uint inc)
    {   // x = phi + 1
        x = resolve(x);
        if (definedOutside(x) || ins[x].op != Op.add || ins[x].ty != cty) return none;
        const one = resolve(ins[x].b), p = resolve(ins[x].a);
        if (!isConst(one) || constVal(one) != 1 || definedOutside(p) || ins[p].op != Op.phi || blockOf[p] != h ||
            ins[p].ty != cty || ins[p].b != 2 || resolve(phiops[ins[p].a + L.kL]) != x) return none;
        inc = x;
        return p;
    }
    Cond cc = cast(Cond)(ins[c].c & 15);
    L.iv = counterOf(ins[c].a, L.inc);
    if (L.iv != none) L.n = resolve(ins[c].b);
    else
    {
        L.iv = counterOf(ins[c].b, L.inc);
        if (L.iv == none) return false;
        L.n = resolve(ins[c].a); cc = condSwap(cc);
    }
    L.i0 = resolve(phiops[ins[L.iv].a + L.kP]);
    if (lb.s0 != h) cc = condNot(cc);
    if (cc != Cond.ult && cc != Cond.lt && cc != Cond.ne) return false;
    if (cty == Ty.i32 && cc != Cond.lt) return false;       // (a counter that does not wrap has the same value in 64 bits)
    L.cc = cc;
    if (!definedOutside(L.n) || !definedOutside(L.i0)) return false;
    listBody();
    return order.n <= 400;
}


private bool tryVec(uint h, uint maxCopies)
{
    Counted L;
    if (!counted(h, L)) return false;
    const P = L.P, latch = L.latch, kP = L.kP, kL = L.kL, n = L.n, iv = L.iv, inc = L.inc, i0 = L.i0, cc = L.cc, cty = L.cty;
    const c = resolve(B[latch].cond);
    auto hb = &B[h];
    uint k;
    vmap.setLen(ins.n); lane.setLen(ins.n); linInv.setLen(ins.n); nuse.setLen(ins.n); lastUse.setLen(ins.n);
    for (uint p = hb.phiHead; p != none; p = phiNext[p]) if (ins[p].op == Op.phi) { kind[p] = K.outside; nuse[p] = 0; lastUse[p] = none; }
    foreach (v; order[]) { nuse[v] = 0; lastUse[v] = none; linInv[v] = none; }
    bool skip(uint v)
    {
        const op = ins[v].op;
        return !(ins[v].fl & Flive) || op == Op.nop || op == Op.copy || isVirtual(op) || op == Op.phi;
    }
    void use(uint x, uint by) { x = resolve(x); if (!definedOutside(x)) { nuse[x]++; lastUse[x] = by; } }
    foreach (v; order[])
    {
        if (skip(v)) continue;
        auto i = &ins[v];
        if (i.op >= Op.call && i.op != Op.sel) return false;
        use(i.a, v);
        if (hasB(i.op)) use(i.b, v);
        if (i.op == Op.sel) use(i.c, v);
    }
    foreach (bi; chain[]) if (B[bi].term == Term.br) use(B[bi].cond, none);

    nstreams = 0; nchecks = 0; nreds = 0;
    // ---- the values carried around the loop
    for (uint p = hb.phiHead; p != none; p = phiNext[p])
    {
        if (ins[p].op != Op.phi || !(ins[p].fl & Flive) || p == iv) continue;
        if (nreds == reds.length || ins[p].b != 2) return false;
        Red r;
        r.phi = p; r.init = resolve(phiops[ins[p].a + kP]); r.next = resolve(phiops[ins[p].a + kL]); r.ty = ins[p].ty;
        if (r.ty < Ty.i32 || r.ty == Ty.v4 || r.ty == Ty.v2) return false;
        uint x = p;
        r.op = Op.nop;
        while (x != r.next)
        {
            if (definedOutside(r.next)) return false;
            if (nuse[x] == 2 && r.op == Op.nop && !isFloat(r.ty))
            {   // a minimum or maximum: cmp (x, y) ? x : y
                const s = r.next;
                if (ins[s].op != Op.sel) return false;
                const sc = resolve(ins[s].c), sa = resolve(ins[s].a), sb = resolve(ins[s].b);
                const y = sa == x ? sb : sa;
                if ((sa != x && sb != x) || sa == sb || definedOutside(sc) || ins[sc].op != Op.cmp || ins[sc].ty != r.ty || nuse[sc] != 1 || nuse[s] != 0) return false;
                const ca = resolve(ins[sc].a), cb = resolve(ins[sc].b);
                if (!(ca == x && cb == y) && !(ca == y && cb == x)) return false;
                const mc = cast(Cond)ins[sc].c;
                if (mc == Cond.eq || mc == Cond.ne || !cmpLanes(mc, r.ty)) return false;
                r.op = Op.cmp;
                x = s;
                continue;
            }
            if (nuse[x] != 1 || lastUse[x] == none) return false;
            const u = lastUse[x];
            auto i = &ins[u];
            if (i.ty != r.ty) return false;
            Op op = i.op;
            if (op == Op.sub && resolve(i.a) == x) op = Op.add;
            if (op != Op.add && op != Op.or && op != Op.xor && op != Op.and && op != Op.fadd) return false;
            if (r.op != Op.nop && (r.op != op || op == Op.fadd)) return false;
            r.op = op;
            x = u;
        }
        if (r.op == Op.nop || nuse[r.next] != 0) return false;
        // two that end in the same instruction are added to each other (a += b; b = a), not reductions
        // (uses by phis are not in nuse)
        foreach (ref o; reds[0 .. nreds]) if (o.next == r.next) return false;
        kind[p] = K.vec; lane[p] = r.ty;
        if (r.op == Op.fadd) { kind[p] = K.ordered; kind[r.next] = K.ordered; }
        reds[nreds++] = r;
    }

    // ---- what each instruction of the loop is
    uint count = 0;
    bool wide = false, narrow = false, ivLanes = false;
    bool addStream(uint base, uint inv, int off, ubyte scale, bool st)
    {
        foreach (ref s; streams[0 .. nstreams])
            if (s.base == base && s.inv == inv && s.off == off && s.scale == scale) { s.store |= st; return true; }
        if (nstreams == streams.length) return false;
        streams[nstreams++] = Stream(base, inv, off, scale, st);
        return true;
    }
    /// Can x be an operand with lanes of type t?
    bool operand(uint x, ubyte t)
    {
        x = resolve(x);
        if (definedOutside(x))
        {
            const op = ins[x].op;
            if (op == Op.cmp || op == Op.fcmp) return false;
            const xt = ins[x].ty;
            return t == Ty.i32 ? xt == Ty.i32 || xt == Ty.i64 : xt == t;
        }
        if (x == iv || x == inc) { ivLanes = true; return t == Ty.i32 || (t == Ty.i64 && cty == Ty.i64); }
        return kind[x] == K.vec && lane[x] == t;
    }
    bool isCounter(uint x)
    {   // the counter in 64 bits
        x = resolve(x);
        return !definedOutside(x) && kind[x] == K.lin;
    }
    kind[iv] = cty == Ty.i64 ? K.lin : K.control; kind[inc] = K.control; kind[c] = K.control;
    linInv[iv] = none;
    // (conditions of the checks)
    foreach (bi; chain[])
    {
        if (B[bi].term != Term.br || bi == latch) continue;
        const ck = resolve(B[bi].cond);
        if (definedOutside(ck) || ins[ck].op != Op.cmp || nuse[ck] != 1) return false;
        kind[ck] = K.control;
    }
    foreach (v; order[])
    {
        if (skip(v) || kind[v] == K.control) continue;
        auto i = &ins[v];
        const op = i.op, ty = i.ty;
        bool ok = false;
        void vec(ubyte t) { kind[v] = K.vec; lane[v] = t; ok = true; if (t == Ty.i64 || t == Ty.f64) wide = true; else narrow = true; }
        if (kind[v] == K.ordered)
        {   // the sum in order: one of the operands is the sum so far
            uint x = resolve(i.a);
            if (!definedOutside(x) && kind[x] == K.ordered) x = resolve(i.b);
            if (!operand(x, ty) || definedOutside(x)) return false;
            if (ty == Ty.f64) wide = true;
            count++;
            continue;
        }
        switch (op)
        {
            case Op.sext:
                if (cty == Ty.i32 && ty == Ty.i64 && i.c == 32 && resolve(i.a) == iv) { kind[v] = K.lin; linInv[v] = none; ok = true; }
                else if (ty == Ty.i64 && i.c == 32 && operand(i.a, Ty.i32)) vec(Ty.i64);
                break;
            case Op.zext:
                if (ty == Ty.i64 && i.c == 32 && operand(i.a, Ty.i32)) vec(Ty.i64);
                break;
            case Op.add:
            {
                const x = resolve(i.a), y = resolve(i.b);
                if (ty == Ty.i64)
                {
                    const xl = isCounter(x), yl = isCounter(y);
                    if ((xl && !yl && linInv[x] == none && definedOutside(y)) || (yl && !xl && linInv[y] == none && definedOutside(x)))
                    {   // the counter and an invariant: an index, unless it is used otherwise
                        kind[v] = K.lin; linInv[v] = xl ? y : x; ok = true;
                        break;
                    }
                    const xi = !definedOutside(x) && kind[x] == K.index, yi = !definedOutside(y) && kind[y] == K.index;
                    if ((xi && definedOutside(y)) || (yi && definedOutside(x)))
                    {
                        const s = xi ? x : y;
                        kind[v] = K.addr; lane[v] = lane[s]; linInv[v] = linInv[s]; ok = true;
                        break;
                    }
                }
                goto case;
            }
            case Op.sub: case Op.and: case Op.or: case Op.xor:
                if ((ty == Ty.i32 || ty == Ty.i64) && operand(i.a, ty) && operand(i.b, ty)) vec(ty);
                break;
            case Op.mul:
                if (ty == Ty.i32 && operand(i.a, ty) && operand(i.b, ty)) vec(ty);
                break;
            case Op.neg: case Op.not_:
                if ((ty == Ty.i32 || ty == Ty.i64) && operand(i.a, ty)) vec(ty);
                break;
            case Op.shl: case Op.shr: case Op.sar:
            {
                const s = resolve(i.b);
                if (!isConst(s)) break;
                const sh = constVal(s) & 0xFF;
                if (op == Op.shl && ty == Ty.i64 && (sh == 2 || sh == 3) && isCounter(i.a))
                {
                    kind[v] = K.index; lane[v] = cast(ubyte)sh; linInv[v] = linInv[resolve(i.a)]; ok = true;
                    break;
                }
                if ((ty == Ty.i32 || ty == Ty.i64) && sh > 0 && sh < (ty == Ty.i32 ? 32 : 64) && !(op == Op.sar && ty == Ty.i64 && !a64) && operand(i.a, ty)) vec(ty);
                break;
            }
            case Op.load: case Op.store:
            {
                const a = resolve(i.a);
                if (definedOutside(a) || kind[a] != K.addr) return false;
                if (ty != Ty.f32 && ty != Ty.i32 && ty != Ty.f64 && ty != Ty.i64) return false;
                if (lane[a] != (tyBytes(ty) == 8 ? 3 : 2)) return false;
                if (op == Op.store && !operand(i.b, ty)) return false;
                if (!addStream(baseOf(a), linInv[a], cast(int)i.c, lane[a], op == Op.store)) return false;
                ok = true;
                if (op == Op.load) vec(ty); else if (lane[a] == 3) wide = true; else narrow = true;
                break;
            }
            case Op.fadd: case Op.fsub: case Op.fmul: case Op.fdiv:
                if (operand(i.a, ty) && operand(i.b, ty)) vec(ty);
                break;
            case Op.fneg: case Op.fabs: case Op.fsqrt:
                if (operand(i.a, ty)) vec(ty);
                break;
            case Op.cvtff:
                if (operand(i.a, ty == Ty.f32 ? Ty.f64 : Ty.f32)) { vec(ty); wide = true; }
                break;
            case Op.i2f:
                if (i.c == 32 && operand(i.a, Ty.i32)) vec(ty);
                else if (i.c == 64 && ty == Ty.f64 && a64 && operand(i.a, Ty.i64)) vec(ty);
                break;
            case Op.f2i:
                if (ty == Ty.i32 && operand(i.a, (i.c & 1) ? Ty.f32 : Ty.f64) && ((i.c & 1) || a64 || !(i.c & 2))) { vec(ty); if (!(i.c & 1)) wide = true; }
                break;
            case Op.cmp: case Op.fcmp:
            {   // a mask; only selects take it
                const fc = op == Op.fcmp;
                if (ty < Ty.i32 || !operand(i.a, ty) || !operand(i.b, ty) || !(fc || cmpLanes(cast(Cond)i.c, ty))) break;
                if (nuse[v] != 1 || lastUse[v] == none || ins[lastUse[v]].op != Op.sel || resolve(ins[lastUse[v]].c) != v) break;
                const st = ins[lastUse[v]].ty;
                if (tyBytes(st) != tyBytes(ty)) break;
                vec(ty);
                lane[v] = Ty.none;
                break;
            }
            case Op.sel:
            {
                const m = resolve(i.c);
                if (definedOutside(m) || kind[m] != K.vec || lane[m] != Ty.none || ty < Ty.i32) break;
                if (operand(i.a, ty) && operand(i.b, ty)) vec(ty);
                break;
            }
            default:
                break;
        }
        if (!ok) return false;
        if (kind[v] == K.vec || op == Op.store) if (++count > 200) return false;
    }
    if (count == 0 || (nstreams == 0 && nreds == 0)) return false;
    // the counter and what is made of it are used as addresses, in the test and in the checks only, or in lanes
    foreach (v; order[])
    {
        if (skip(v)) continue;
        auto i = &ins[v];
        bool bad(uint x, bool asAddr)
        {
            x = resolve(x);
            if (definedOutside(x)) return false;
            switch (kind[x])
            {
                case K.lin:
                    if (kind[v] == K.lin || kind[v] == K.index || kind[v] == K.control) return false;
                    if (x == iv) return false;      // (in lanes: operand() said so)
                    return true;
                case K.index: return kind[v] != K.addr;
                case K.addr: return !asAddr;
                case K.control: return x != inc && x != iv;
                default: return false;
            }
        }
        const mem = i.op == Op.load || i.op == Op.store;
        if (bad(i.a, mem)) return false;
        if (hasB(i.op) && bad(i.b, false)) return false;
    }
    // the checks: counter + invariant < length
    foreach (bi; chain[])
    {
        if (B[bi].term != Term.br || bi == latch) continue;
        const ck = resolve(B[bi].cond);
        auto i = &ins[ck];
        if (i.ty != Ty.i64) return false;
        uint x = resolve(i.a), y = resolve(i.b);
        Cond ok = cast(Cond)i.c;
        if (!(B[B[bi].s0].reach && B[B[bi].s0].loop == h)) ok = condNot(ok);
        if (!isCounter(x)) { const t = x; x = y; y = t; ok = condSwap(ok); }
        if (!isCounter(x) || !definedOutside(y) || ok != Cond.ult) return false;
        bool have = false;
        foreach (ref q; checks[0 .. nchecks]) if (q.inv == linInv[x] && q.len == y) have = true;
        if (have) continue;
        if (nchecks == checks.length) return false;
        checks[nchecks++] = Check(linInv[x], y);
    }
    // ---- is it worth it?
    const uint VF = wide ? 2 : 4;
    bool ordered = false;
    uint work = 0;
    foreach (v; order[])
    {
        if (skip(v) || (kind[v] != K.vec && ins[v].op != Op.store && kind[v] != K.ordered)) continue;
        const op = ins[v].op;
        work += op == Op.fdiv || op == Op.fsqrt ? 6 : 1;
        if (kind[v] == K.ordered) { ordered = true; continue; }
    }
    if (ordered && work < (VF == 2 ? 5 : 6)) return false;
    if (VF == 2 && work < 2) return false;
    uint UF = ordered || count > 12 || maxCopies < 2 ? 1 : 2;       // copies of the body
    if (UF == 2 && isConst(n) && isConst(i0) && constVal(n) - constVal(i0) < 4 * VF) UF = 1;
    const uint step = VF * UF;
    // streams of the same base: their offsets are the same, or at least as far apart as is done at once
    const int apart = 16 * UF;
    foreach (s; 0 .. nstreams)
        foreach (t; s + 1 .. nstreams)
        {
            const x = &streams[s], y = &streams[t];
            if (x.base != y.base || !(x.store || y.store)) continue;
            if (x.scale != y.scale) return false;
            if (x.inv != y.inv) continue;           // (checked where the loop starts)
            const d = x.off - y.off;
            if (d > -apart && d < apart) return false;
        }

    // ---- the vector loop
    const saveCur = cur;
    const C = newBlock(), VP = newBlock(), VH = newBlock(), VX = newBlock(), S = newBlock();
    // C: the checks, and where the vector loop stops
    startBlock(C);
    const i64 = Ty.i64;
    const i064 = cty == Ty.i64 ? i0 : ext(Op.sext, i64, i0, 32);
    uint ok = moreThan(L, step);
    uint streamAddr(ref Stream s)
    {
        uint a = s.base;
        if (s.inv != none) a = binop(Op.add, i64, a, binop(Op.shl, i64, s.inv, konst(i64, s.scale)));
        return s.off ? binop(Op.add, i64, a, konst(i64, s.off)) : a;
    }
    foreach (s; 0 .. nstreams)
    {
        foreach (t; 0 .. nstreams)
        {
            if (t == s || !streams[s].store || (streams[t].base == streams[s].base && streams[t].inv == streams[s].inv)) continue;
            if (streams[t].store && t < s) continue;       // (the pair is checked once)
            const as = streamAddr(streams[s]), at = streamAddr(streams[t]);
            uint good;
            if (streams[s].scale == streams[t].scale)
            {   // the difference is 0, or at least the bytes done at once either way
                const d = binop(Op.sub, i64, as, at);
                const far = cmpop(Cond.ugt, i64, binop(Op.add, i64, d, konst(i64, apart - 1)), konst(i64, 2 * (apart - 1)));
                const same = cmpop(Cond.eq, i64, d, konst(i64, 0));
                good = binop(Op.or, Ty.i32, far, same);
            }
            else
            {   // one ends before the other starts
                uint end(uint a, ref Stream m, uint x) { return binop(Op.add, i64, a, binop(Op.shl, i64, x, konst(i64, m.scale))); }
                const x0 = i064, x1 = binop(Op.add, i64, i064, tripsOf(L));
                good = binop(Op.or, Ty.i32, cmpop(Cond.ule, i64, end(as, streams[s], x1), end(at, streams[t], x0)),
                                            cmpop(Cond.ule, i64, end(at, streams[t], x1), end(as, streams[s], x0)));
            }
            ok = binop(Op.and, Ty.i32, ok, good);
        }
    }
    const okc = isConst(ok) || ins[ok].op == Op.cmp ? ok : cmpop(Cond.ne, Ty.i32, ok, konst(Ty.i32, 0));
    endBlock();
    // VP: where the vector loop stops
    startBlock(VP);
    const done = binop(Op.and, i64, binop(Op.sub, i64, tripsOf(L), konst(i64, 1)), konst(i64, ~cast(long)(step - 1)));
    const nv = binop(Op.add, i64, i064, done);
    // the scale of the offset the vector loop counts: that of the wider accesses
    const uint cscale = wide ? 3 : 2;
    const vb0 = binop(Op.shl, i64, i064, konst(i64, cscale));
    const vbe = binop(Op.shl, i64, nv, konst(i64, cscale));
    uint[streams.length] sbase = void;
    foreach (s; 0 .. nstreams)
    {   // the address of each stream but for its constant
        auto st = streams[s]; st.off = 0;
        sbase[s] = streamAddr(st);
    }
    bool halfScale = false;
    foreach (s; 0 .. nstreams) if (streams[s].scale != cscale) halfScale = true;
    const vh0 = halfScale ? binop(Op.shl, i64, i064, konst(i64, 2)) : none;
    endBlock();
    // VP: the invariants in every lane, made while the body is made: they go on VP's list of hoisted instructions
    hoistNext.setLen(ins.n + 1024);
    dupOf.n = 0;
    uint inVP(Op op, ubyte ty, uint x, uint y)
    {
        const d = emitRaw(op, ty, x, y, 0, Fhoisted);
        blockOf[d] = VP;
        hoistNext.setLen(ins.n + 1024);
        hoistNext[d] = none;
        if (B[VP].hoistTail == none) B[VP].hoistHead = d; else hoistNext[B[VP].hoistTail] = d;
        B[VP].hoistTail = d;
        return d;
    }
    static ubyte vty(ubyte t) { return t == Ty.i64 || t == Ty.f64 ? Ty.v2 : Ty.v4; }
    uint dup(uint x, ubyte t)
    {
        for (uint kk = 0; kk + 2 < dupOf.n; kk += 3) if (dupOf[kk] == x && dupOf[kk + 1] == vty(t)) return dupOf[kk + 2];
        const d = inVP(Op.vdup, vty(t), x, 0);
        dupOf.push(x); dupOf.push(vty(t)); dupOf.push(d);
        return d;
    }
    // VH: the body, VF lanes at a time, UF times
    addEdge(VP, VH);
    addEdge(VH, VH);
    startBlock(VH);
    /// A phi of VH: `first` from VP, the other operand filled in later
    uint loopPhi(ubyte ty, uint first)
    {   // (the newest edge, VH -> VH, is first)
        const at = phiops.n; phiops.push(none); phiops.push(first);
        const p = emitRaw(Op.phi, ty, at, 2, 0);
        phiNext.setLen(ins.n);
        phiNext[p] = B[VH].phiHead; B[VH].phiHead = p;
        return p;
    }
    void close(uint p, uint v) { phiops[ins[p].a] = v; }
    const vb = loopPhi(i64, vb0);
    const vh = halfScale ? loopPhi(i64, vh0) : none;
    uint[2] ivPhi = none;          // the counter in lanes of 32 and of 64 bits
    uint ivStart(ubyte t)
    {
        const w = t == Ty.i64;
        if (ivPhi[w] == none)
            ivPhi[w] = loopPhi(vty(t), inVP(Op.viota, vty(t), dup(i064, t), 0));
        return ivPhi[w];
    }
    foreach (ref r; reds[0 .. nreds])
    {
        r.acc = none;
        if (r.op == Op.fadd) { r.acc = r.vphi[0] = loopPhi(r.ty, r.init); continue; }
        foreach (u; 0 .. UF)
            r.vphi[u] = loopPhi(vty(r.ty), dup(r.op == Op.cmp ? r.init : konst(r.ty, r.op == Op.and ? ~0UL : 0), r.ty));
    }
    addrOf.n = 0;
    if (UF == 2) vmap2.setLen(ins.n);
    uint* map(uint u) { return u ? vmap2.p : vmap.p; }
    uint vaddr(uint s)
    {
        for (uint kk = 0; kk + 1 < addrOf.n; kk += 2) if (addrOf[kk] == s) return addrOf[kk + 1];
        const a = emitRaw(Op.add, i64, sbase[s], streams[s].scale == cscale ? vb : vh, 0);
        foreach (q; 0 .. nstreams)
            if (sbase[q] == sbase[s] && streams[q].scale == streams[s].scale) { addrOf.push(q); addrOf.push(a); }
        return a;
    }
    void copyOf(uint v, uint u)
    {
        uint vecOf(uint x, ubyte t)
        {
            x = resolve(x);
            if (definedOutside(x)) return dup(x, t);
            if (x == iv || x == inc)
            {
                const k0 = u * VF + (x == inc);
                const s = ivStart(t);
                return k0 ? emitRaw(Op.add, vty(t), s, dup(konst(t, k0), t), 0) : s;
            }
            return map(u)[x];
        }
        const Ins ii = ins[v];
        const(Ins)* i = &ii;
        if (!(i.fl & Flive)) return;
        const op = i.op;
        if (op != Op.store && kind[v] != K.vec && kind[v] != K.ordered) return;
        if (op == Op.nop || op == Op.copy || isVirtual(op) || op == Op.phi) return;
        uint r = none;
        const ubyte t = kind[v] == K.vec && lane[v] != Ty.none ? lane[v] : i.ty;
        if (kind[v] == K.ordered)
        {   // lane by lane
            foreach (ref rd; reds[0 .. nreds])
            {
                if (rd.next != v) continue;
                const first = resolve(i.a) == rd.phi;
                const x = vecOf(first ? i.b : i.a, t);
                foreach (q; 0 .. VF)
                {
                    const l = emitRaw(Op.vlane, t, x, 0, q);
                    rd.acc = emitRaw(Op.fadd, t, first ? rd.acc : l, first ? l : rd.acc, 0);
                }
            }
            return;
        }
        switch (op)
        {
            case Op.load:
            case Op.store:
            {
                const a = resolve(i.a);
                uint s = 0;
                while (!(streams[s].base == baseOf(a) && streams[s].inv == linInv[a] && streams[s].off == cast(int)i.c && streams[s].scale == lane[a])) s++;
                // (4 byte elements next to 8 byte ones: two of them are 8 bytes)
                const half = wide && lane[a] == 2;
                const ubyte mt = half ? Ty.f64 : vty(i.ty);
                const at = i.c + u * (half ? 8 : 16);
                if (op == Op.load) r = emitRaw(Op.load, mt, vaddr(s), i.b, at);
                else { const val = vecOf(i.b, i.ty); emitRaw(Op.store, mt, vaddr(s), val, at); }
                break;
            }
            case Op.cmp: case Op.fcmp:
            {
                const x = vecOf(i.a, i.ty), y = vecOf(i.b, i.ty);
                r = emitRaw(op == Op.cmp ? Op.vcmp : Op.vfcmp, vty(i.ty), x, y, i.c);
                break;
            }
            case Op.sel:
            {
                const m = resolve(i.c);
                const x = vecOf(i.a, t), y = vecOf(i.b, t);
                const mm = a64 && t == Ty.i32 && ins[m].op == Op.cmp ? minMax(ins[m], resolve(i.a), resolve(i.b)) : -1;
                r = mm >= 0 ? emitRaw(Op.vminmax, vty(t), x, y, mm) : emitRaw(Op.sel, vty(t), x, y, map(u)[m]);
                break;
            }
            case Op.shl: case Op.shr: case Op.sar:
            {
                const x = vecOf(i.a, t);
                r = emitRaw(op, vty(t), x, i.b, cast(uint)constVal(resolve(i.b)) & 0xFF);
                break;
            }
            case Op.sext: case Op.zext:
            {
                const x = vecOf(i.a, Ty.i32);
                r = emitRaw(op, Ty.v2, x, 0, 32);
                break;
            }
            case Op.cvtff:
            {
                const x = vecOf(i.a, t == Ty.f32 ? Ty.f64 : Ty.f32);
                r = emitRaw(op, vty(t), x, 0, 0);
                break;
            }
            case Op.i2f:
            {
                const x = vecOf(i.a, i.c == 64 ? Ty.i64 : Ty.i32);
                r = emitRaw(op, vty(t), x, 0, i.c);
                break;
            }
            case Op.f2i:
            {
                const x = vecOf(i.a, (i.c & 1) ? Ty.f32 : Ty.f64);
                r = emitRaw(op, vty(t), x, 0, i.c);
                break;
            }
            default:
            {
                const x = vecOf(i.a, t), y = hasB(op) ? vecOf(i.b, t) : 0;
                r = emitRaw(op, vty(t), x, y, 0);
                break;
            }
        }
        if (r != none) map(u)[v] = r;
    }
    foreach (u; 0 .. UF)
        foreach (ref r; reds[0 .. nreds]) map(u)[r.phi] = r.vphi[r.op == Op.fadd ? 0 : u];
    // each instruction of all copies together, which makes pairs of the loads and of the stores, if there are
    // registers for that (no two accesses of different copies are to the same place: see `apart`)
    if (a64) foreach (v; order[]) foreach (u; 0 .. UF) copyOf(v, u);
    else foreach (u; 0 .. UF) foreach (v; order[]) copyOf(v, u);
    foreach (u; 0 .. UF)
        foreach (ref r; reds[0 .. nreds]) close(r.vphi[r.op == Op.fadd ? 0 : u], r.op == Op.fadd ? r.acc : map(u)[r.next]);
    foreach (w; 0 .. 2)
        if (ivPhi[w] != none)
        {
            const ubyte t = w ? Ty.i64 : Ty.i32;
            close(ivPhi[w], emitRaw(Op.add, vty(t), ivPhi[w], dup(konst(t, step), t), 0));
        }
    if (halfScale) close(vh, emitRaw(Op.add, i64, vh, konst(i64, step << 2), 0));
    const vb1 = emitRaw(Op.add, i64, vb, konst(i64, step << cscale), 0);
    close(vb, vb1);
    const again = emitRaw(Op.cmp, i64, vb1, vbe, Cond.ne);
    endBlock();
    // VX: the sums
    startBlock(VX);
    addEdge(VH, VX);
    uint[reds.length] total = void;
    foreach (ri, ref r; reds[0 .. nreds])
    {
        if (r.op == Op.fadd) { total[ri] = r.acc; continue; }
        const s = &ins[r.next];
        uint combine(uint x, uint y, ubyte ty)
        {
            if (r.op != Op.cmp) return emitRaw(r.op, ty, x, y, 0);
            // the select of the loop, with x for the minimum or maximum so far
            const Ins si = ins[r.next], sc = ins[resolve(ins[r.next].c)];
            uint pick(uint o) { return resolve(o) == r.phi ? x : y; }
            const m = emitRaw(ty >= Ty.i64 && ty != Ty.i64 ? Op.vcmp : Op.cmp, ty == Ty.i32 || ty == Ty.i64 ? r.ty : ty, pick(sc.a), pick(sc.b), sc.c);
            return emitRaw(Op.sel, ty, pick(si.a), pick(si.b), m);
        }
        uint x = resolve(phiops[ins[r.vphi[0]].a]);
        foreach (u; 1 .. UF) x = combine(x, resolve(phiops[ins[r.vphi[u]].a]), vty(r.ty));
        uint t = r.op == Op.cmp ? none : r.init;
        foreach (q; 0 .. r.ty == Ty.i64 || !wide ? 16 / tyBytes(r.ty) : 2)
        {
            const l = emitRaw(Op.vlane, r.ty, x, 0, q);
            t = t == none ? l : combine(t, l, r.ty);
        }
        total[ri] = t;
    }
    endBlock();
    // S: where the scalar loop starts
    addEdge(C, S);
    addEdge(VX, S);
    const si = manualPhi(cty, S, i0, nv);
    foreach (ri, ref r; reds[0 .. nreds])
    {
        const start = manualPhi(r.ty, S, r.init, total[ri]);     // (first: it can move phiops)
        phiops[ins[r.phi].a + kP] = start;
    }
    // control flow
    B[C].term = Term.br; B[C].cond = okc; B[C].s0 = VP; B[C].s1 = S;
    addEdge(C, VP);
    B[VP].term = Term.jmp; B[VP].s0 = VH;
    B[VH].term = Term.br; B[VH].cond = again; B[VH].s0 = VH; B[VH].s1 = VX;
    B[VX].term = Term.jmp; B[VX].s0 = S;
    B[S].term = Term.jmp; B[S].s0 = h;
    const uint[5] nbs = [C, VP, VH, VX, S];
    foreach (nb; nbs) { B[nb].sealed = true; B[nb].memEpoch = B[P].memEpoch; B[nb].reach = true; }
    B[P].s0 = C;
    addEdge(P, C);
    for (uint e = B[h].predHead; e != none; e = edges[e].next) if (edges[e].from == P) { edges[e].from = S; break; }
    phiops[ins[iv].a + kP] = si;
    cur = saveCur;
    return true;
}

/// Whether the loop L goes round more than k times before the end or the first check that fails: made in the current block
private uint moreThan(ref Counted L, uint k)
{
    const i64 = Ty.i64, n = L.n, i0 = L.i0;
    const signed = L.cc == Cond.lt;
    uint ok = konst(Ty.i32, 1);
    void also(uint c) { ok = isConst(ok) && constVal(ok) ? c : binop(Op.and, Ty.i32, ok, c); }
    /// at < end and end - at > k; at is not negative if it is a constant
    void ahead(uint at, uint end)
    {
        if (isConst(at) && constVal(at) < int.max) { also(cmpop(Cond.ugt, i64, end, konst(i64, constVal(at) + k))); return; }
        also(cmpop(Cond.ult, i64, at, end));
        also(cmpop(Cond.ugt, i64, binop(Op.sub, i64, end, at), konst(i64, k)));
    }
    const i064 = L.cty == i64 ? i0 : ext(Op.sext, i64, i0, 32);
    if (isConst(i0) && constVal(i0) < int.max - 64)
        also(cmpop(signed ? Cond.gt : Cond.ugt, L.cty, n, konst(L.cty, constVal(i0) + k)));
    else if (L.cty == Ty.i32)
        also(cmpop(Cond.gt, i64, ext(Op.sext, i64, n, 32), binop(Op.add, i64, i064, konst(i64, k))));
    else if (signed)
    {
        also(cmpop(Cond.gt, i64, n, i0));
        also(cmpop(Cond.ugt, i64, binop(Op.sub, i64, n, i0), konst(i64, k)));
    }
    else ahead(i0, n);
    foreach (ref q; checks[0 .. nchecks]) ahead(firstIndex(L, q), q.len);
    return ok;
}

/// What check q looks at the first time round
private uint firstIndex(ref Counted L, ref Check q)
{
    uint at = L.cty == Ty.i64 ? L.i0 : ext(Op.sext, Ty.i64, L.i0, 32);
    if (q.inv != none) at = binop(Op.add, Ty.i64, q.inv, at);
    return q.off ? binop(Op.add, Ty.i64, at, konst(Ty.i64, q.off)) : at;
}

/// How often the loop L goes round before the end or the first check that fails, if that is at least once
private uint tripsOf(ref Counted L)
{
    const i64 = Ty.i64;
    const wide = L.cty == i64;
    const n64 = wide ? L.n : ext(Op.sext, i64, L.n, 32), i064 = wide ? L.i0 : ext(Op.sext, i64, L.i0, 32);
    uint T = binop(Op.sub, i64, n64, i064);
    foreach (ref q; checks[0 .. nchecks])
    {
        const at = firstIndex(L, q);
        if (at == i064 && q.len == n64) continue;
        const left = binop(Op.sub, i64, q.len, at);
        const less = cmpop(Cond.ult, i64, left, T);
        T = isConst(less) ? (constVal(less) ? left : T) : emitRaw(Op.sel, i64, left, T, less);
    }
    return T;
}

/* A small counted loop that was not vectorised is done UF iterations at a time, without the tests between them:
 *
 *     P:  ... jmp C
 *     C:  more than UF iterations before the end or the first check that fails ? D : S
 *     D:  nv: the counter behind a multiple of UF iterations, with at least one left; jmp U
 *     U:  UF copies of the body; while the counter has not reached nv; then S
 *     S:  the values so far from C or U; jmp to the loop, which does the rest (at least one iteration)
 */
private bool tryCopies(uint h, uint maxCopies)
{
    Counted L;
    if (maxCopies < 2 || !counted(h, L)) return false;
    const n = L.n, i0 = L.i0, iv = L.iv, cty = L.cty, i64 = Ty.i64;
    // ---- what goes up by a constant each time round: the value of iteration k is that of the first one + k * by
    linInv.setLen(ins.n); vmap.setLen(ins.n); nuse.setLen(ins.n);
    linBy.setLen(ins.n);
    foreach (v; order[]) { linInv[v] = 0; vmap[v] = none; nuse[v] = 0; }
    for (uint p = B[h].phiHead; p != none; p = phiNext[p])
    {
        if (ins[p].op != Op.phi || !(ins[p].fl & Flive)) continue;
        if (ins[p].b != 2 || isVec(ins[p].ty)) return false;
        linInv[p] = 0; vmap[p] = none; nuse[p] = 0;
        const x = resolve(phiops[ins[p].a + L.kL]);
        if (isFloat(ins[p].ty) || definedOutside(x) || ins[x].op != Op.add || ins[x].ty != ins[p].ty || resolve(ins[x].a) != p) continue;
        const by = resolve(ins[x].b);
        if (!isConst(by)) continue;
        linInv[p] = 1; linBy[p] = sconstVal(by);
    }
    bool isLin(uint x) { return !definedOutside(x) && linInv[x] != 0; }
    uint size = 0;
    foreach (v; order[])
    {
        auto i = &ins[v];
        const op = i.op;
        if (!(i.fl & Flive) || op == Op.nop || op == Op.copy || isVirtual(op) || op == Op.phi) continue;
        if ((op >= Op.call && op != Op.sel) || isVec(i.ty) || (op >= Op.sdiv && op <= Op.umod) || op == Op.fdiv || op == Op.fsqrt || op == Op.ehreg) return false;
        const x = resolve(i.a), y = hasB(op) ? resolve(i.b) : none;
        long by = 0;
        bool lin = false;
        if (!isFloat(i.ty)) switch (op)
        {
            case Op.add: lin = (isLin(x) || isLin(y)) && (isLin(x) || definedOutside(x)) && (isLin(y) || definedOutside(y)); if (lin) by = (isLin(x) ? linBy[x] : 0) + (isLin(y) ? linBy[y] : 0); break;
            case Op.sub: lin = isLin(x) && definedOutside(y); if (lin) by = linBy[x]; break;
            case Op.shl: lin = isLin(x) && isConst(y) && constVal(y) < 32; if (lin) by = linBy[x] << constVal(y); break;
            case Op.sext: lin = cty == Ty.i32 && (x == iv || x == L.inc) && i.c == 32; if (lin) by = 1; break;   // (it does not wrap)
            default: break;
        }
        if (lin && by == cast(int)by) { linInv[v] = 1; linBy[v] = by; continue; }
        size++;
    }
    // the checks that leave the loop: counter + invariant < length
    nchecks = 0;
    foreach (bi; chain[])
    {
        if (B[bi].term != Term.br || bi == L.latch) continue;
        const ck = resolve(B[bi].cond);
        if (definedOutside(ck) || ins[ck].op != Op.cmp || ins[ck].ty != i64) return false;
        uint x = resolve(ins[ck].a), y = resolve(ins[ck].b);
        Cond ok = cast(Cond)ins[ck].c;
        if (!(B[B[bi].s0].reach && B[B[bi].s0].loop == h)) ok = condNot(ok);
        if (!isLin(x)) { const t = x; x = y; y = t; ok = condSwap(ok); }
        if (!isLin(x) || !definedOutside(y) || ok != Cond.ult || linBy[x] != 1) return false;
        size--;
        // x is the counter + something
        uint inv = none;
        long off = 0;
        while (x != iv)
        {
            if (definedOutside(x)) return false;
            if (x == L.inc) { off++; break; }
            const a = resolve(ins[x].a), b = resolve(ins[x].b);
            if (ins[x].op == Op.sext) { x = a; continue; }
            if (ins[x].op != Op.add || ins[x].ty != i64) return false;
            const o = definedOutside(b) ? b : a;
            x = definedOutside(b) ? a : b;
            if (isConst(o)) off += constVal(o);
            else if (inv != none || !definedOutside(o)) return false;
            else inv = o;
        }
        if (off != cast(int)off || nchecks == checks.length) return false;
        checks[nchecks++] = Check(inv, y, cast(int)off);
    }
    if (size > 20 || size == 0) return false;
    size--;             // the test
    uint UF = size <= 8 ? 4 : 2;
    if (UF > maxCopies) UF = maxCopies;
    if (isConst(n) && isConst(i0) && constVal(n) - constVal(i0) < 4 * UF) return false;

    // ---- the new blocks
    const saveCur = cur;
    const C = newBlock(), D = newBlock(), U = newBlock(), S = newBlock();
    startBlock(C);
    const ok = moreThan(L, UF);
    const okc = isConst(ok) || ins[ok].op == Op.cmp ? ok : cmpop(Cond.ne, Ty.i32, ok, konst(Ty.i32, 0));
    endBlock();
    startBlock(D);
    const done = binop(Op.and, i64, binop(Op.sub, i64, tripsOf(L), konst(i64, 1)), konst(i64, ~cast(long)(UF - 1)));
    const nv = binop(Op.add, cty, i0, done);
    endBlock();
    // U: the copies
    addEdge(D, U);
    addEdge(U, U);
    startBlock(U);
    chainPhi.n = 0;
    for (uint p = B[h].phiHead; p != none; p = phiNext[p])
    {   // (the newest edge, U -> U, is first; its operand comes later)
        if (ins[p].op != Op.phi || !(ins[p].fl & Flive)) continue;
        const at = phiops.n; phiops.push(none); phiops.push(resolve(phiops[ins[p].a + L.kP]));
        const q = emitRaw(Op.phi, ins[p].ty, at, 2, 0);
        phiNext.setLen(ins.n);
        phiNext[q] = B[U].phiHead; B[U].phiHead = q;
        chainPhi.push(p); chainPhi.push(q);
        vmap[p] = q;
    }
    // (vmap: of the values that go up by a constant those of the first copy, of the others those of the last one)
    foreach (u; 0 .. UF)
    {
        uint of(uint x)
        {
            x = resolve(x);
            if (definedOutside(x)) return x;
            if (!u || !linInv[x]) return vmap[x];
            return linBy[x] ? emitRaw(Op.add, ins[x].ty, vmap[x], konst(ins[x].ty, linBy[x] * u), 0) : vmap[x];
        }
        if (u)
        {   // the values the last copy hands on
            for (uint kk = 0; kk < chainPhi.n; kk += 2)
            {
                const p = chainPhi[kk];
                if (linInv[p]) continue;
                const x = resolve(phiops[ins[p].a + L.kL]);
                // (a value that goes up by a constant: the one of the copy before)
                nuse[p] = definedOutside(x) ? x : !linInv[x] ? vmap[x] : u == 1 || !linBy[x] ? vmap[x] :
                    emitRaw(Op.add, ins[x].ty, vmap[x], konst(ins[x].ty, linBy[x] * (u - 1)), 0);
            }
            for (uint kk = 0; kk < chainPhi.n; kk += 2) if (!linInv[chainPhi[kk]]) vmap[chainPhi[kk]] = nuse[chainPhi[kk]];
        }
        foreach (v; order[])
        {
            const Ins i = ins[v];
            const op = i.op;
            if (!(i.fl & Flive) || op == Op.nop || op == Op.copy || isVirtual(op) || op == Op.phi) continue;
            if (u && linInv[v]) continue;
            if (op == Op.load || op == Op.store)
            {
                const x = resolve(i.a);
                const val = op == Op.store ? of(i.b) : i.b;
                long off = cast(int)i.c;
                uint a = x;
                if (!definedOutside(x)) { a = vmap[x]; if (linInv[x]) off += linBy[x] * u; }
                if (off != cast(int)off) { a = of(x); off = cast(int)i.c; }
                vmap[v] = emitRaw(op, i.ty, a, val, cast(uint)off, i.fl & (Fvolatile | Foffs));
                continue;
            }
            const a = of(i.a), b = hasB(op) ? of(i.b) : i.b, c = op == Op.sel ? of(i.c) : i.c;
            vmap[v] = emitRaw(op, i.ty, a, b, c);
        }
    }
    uint ivNext;
    for (uint kk = 0; kk < chainPhi.n; kk += 2)
    {
        const p = chainPhi[kk], q = chainPhi[kk + 1];
        uint r;
        if (linInv[p]) r = emitRaw(Op.add, ins[p].ty, q, konst(ins[p].ty, linBy[p] * UF), 0);
        else
        {
            const x = resolve(phiops[ins[p].a + L.kL]);
            r = definedOutside(x) ? x : !linInv[x] || !linBy[x] ? vmap[x] : emitRaw(Op.add, ins[x].ty, vmap[x], konst(ins[x].ty, linBy[x] * (UF - 1)), 0);
        }
        phiops[ins[q].a] = r;
        if (p == iv) ivNext = r;
    }
    const again = emitRaw(Op.cmp, cty, ivNext, nv, Cond.ne);
    endBlock();
    // S: where the loop starts now
    addEdge(C, S);
    addEdge(U, S);
    for (uint kk = 0; kk < chainPhi.n; kk += 2)
    {
        const p = chainPhi[kk], q = chainPhi[kk + 1], at = ins[p].a + L.kP;
        const start = manualPhi(ins[p].ty, S, resolve(phiops[at]), p == iv ? nv : resolve(phiops[ins[q].a]));     // (first: it can move phiops)
        phiops[at] = start;
    }
    B[C].term = Term.br; B[C].cond = okc; B[C].s0 = D; B[C].s1 = S;
    addEdge(C, D);
    B[D].term = Term.jmp; B[D].s0 = U;
    B[U].term = Term.br; B[U].cond = again; B[U].s0 = U; B[U].s1 = S;
    B[S].term = Term.jmp; B[S].s0 = h;
    const uint[4] nbs = [C, D, U, S];
    foreach (nb; nbs) { B[nb].sealed = true; B[nb].memEpoch = B[L.P].memEpoch; B[nb].reach = true; }
    B[L.P].s0 = C;
    addEdge(L.P, C);
    for (uint e = B[h].predHead; e != none; e = edges[e].next) if (edges[e].from == L.P) { edges[e].from = S; break; }
    cur = saveCur;
    return true;
}

/// What (c ? a : b) is with the comparison c: 0 the signed minimum of a and b, 1 the maximum, 2 and 3 the unsigned ones, else -1
private int minMax(ref Ins c, uint a, uint b)
{
    auto cc = cast(Cond)c.c;
    const x = resolve(c.a), y = resolve(c.b);
    if (x == b && y == a) cc = condSwap(cc);
    else if (x != a || y != b) return -1;
    switch (cc)
    {
        case Cond.lt: case Cond.le: return 0;
        case Cond.gt: case Cond.ge: return 1;
        case Cond.ult: case Cond.ule: return 2;
        case Cond.ugt: case Cond.uge: return 3;
        default: return -1;
    }
}

/// The invariant part of the address v (K.addr)
private uint baseOf(uint v)
{
    const x = resolve(ins[v].a);
    return definedOutside(x) ? x : resolve(ins[v].b);
}

/// Can the target compare lanes of type t this way?
private bool cmpLanes(Cond c, ubyte t)
{
    if (a64) return true;
    return t == Ty.i32 && c <= Cond.ge;
}
