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
    Vec!uint nuse, lastUse; // per instruction: uses in the loop, and the last one
    Vec!uint vmap;          // per instruction: its vector value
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
private struct Check { uint inv, len; }         // the loop leaves where counter + inv is not below len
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
    __gshared int off = -1, maxCopies = 2;
    if (off < 0)
    {
        off = getenv("DMD_KERN_NOVEC") !is null;
        if (auto e = getenv("DMD_KERN_VECCOPIES")) maxCopies = atoi(e);
    }
    if (off) return false;
    bool any = false;
    const nrpo = rpoList.n;
    foreach (ri; 0 .. nrpo)
    {
        const h = rpoList[ri];
        if (h >= B.n || B[h].loop != h || loopEnd[h] == none) continue;
        if (tryVec(h, maxCopies)) any = true;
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

private bool tryVec(uint h, uint maxCopies)
{
    auto hb = &B[h];
    if (hb.npred != 2) return false;
    const P = preheader[h];
    if (P == none || B[P].term != Term.jmp || B[P].s0 != h) return false;
    inLoopB.setLen(B.n);
    foreach (b; 0 .. B.n) inLoopB[b] = 0;
    // the blocks of the loop: a chain from the header to the one that branches back
    chain.n = 0;
    uint b = h, latch = none;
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
            if (bb.s0 == h || bb.s1 == h) { latch = b; break; }
            // a check: on in the block that comes next, else out of the loop
            const in0 = B[bb.s0].reach && B[bb.s0].loop == h, in1 = B[bb.s1].reach && B[bb.s1].loop == h;
            if (in0 == in1) return false;
            b = in0 ? bb.s0 : bb.s1;
            continue;
        }
        if (bb.term != Term.jmp || bb.s0 == h) return false;
        b = bb.s0;
    }
    if (latch == none || loopEnd[h] - hb.rpo + 1 < chain.n) return false;
    const lb = &B[latch];
    const exitB = lb.s0 == h ? lb.s1 : lb.s0;
    if (inLoopB[exitB]) return false;
    uint kP = none, kL = none, k = 0;
    for (uint e = hb.predHead; e != none; e = edges[e].next, k++)
    {
        if (edges[e].from == P) kP = k;
        else if (edges[e].from == latch) kL = k;
    }
    if (kP == none || kL == none) return false;
    // the test: on while inc < n (or inc != n), which tells the counter
    const c = resolve(lb.cond);
    if (c == none || ins[c].op != Op.cmp || (ins[c].ty != Ty.i64 && ins[c].ty != Ty.i32) || !inLoopB[blockOf[c]]) return false;
    const cty = ins[c].ty;
    uint counterOf(uint x, ref uint inc)
    {   // x = phi + 1
        x = resolve(x);
        if (definedOutside(x) || ins[x].op != Op.add || ins[x].ty != cty) return none;
        const one = resolve(ins[x].b), p = resolve(ins[x].a);
        if (!isConst(one) || constVal(one) != 1 || definedOutside(p) || ins[p].op != Op.phi || blockOf[p] != h ||
            ins[p].ty != cty || ins[p].b != 2 || resolve(phiops[ins[p].a + kL]) != x) return none;
        inc = x;
        return p;
    }
    Cond cc = cast(Cond)(ins[c].c & 15);
    uint n, inc, iv = counterOf(ins[c].a, inc);
    if (iv != none) n = resolve(ins[c].b);
    else
    {
        iv = counterOf(ins[c].b, inc);
        if (iv == none) return false;
        n = resolve(ins[c].a); cc = condSwap(cc);
    }
    const i0 = resolve(phiops[ins[iv].a + kP]);
    if (lb.s0 != h) cc = condNot(cc);
    if (cc != Cond.ult && cc != Cond.lt && cc != Cond.ne) return false;
    if (cty == Ty.i32 && cc != Cond.lt) return false;       // (a counter that does not wrap has the same value in 64 bits)
    if (!definedOutside(n) || !definedOutside(i0)) return false;

    // ---- the instructions of the loop in order: each block's own, then what was hoisted to its end (if-conversion)
    kind.setLen(ins.n); vmap.setLen(ins.n); lane.setLen(ins.n); linInv.setLen(ins.n); nuse.setLen(ins.n); lastUse.setLen(ins.n);
    order.n = 0;
    foreach (bi; chain[])
    {
        foreach (v; B[bi].first .. B[bi].last)
            if (blockOf[v] == bi && !(ins[v].fl & Fhoisted)) { kind[v] = K.outside; order.push(v); }
        for (uint hh = B[bi].hoistHead; hh != none; hh = hoistNext[hh]) { kind[hh] = K.outside; order.push(hh); }
        if (order.n > 400) return false;
    }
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
    const n64 = cty == Ty.i64 ? n : ext(Op.sext, i64, n, 32), i064 = cty == Ty.i64 ? i0 : ext(Op.sext, i64, i0, 32);
    uint T = binop(Op.sub, i64, n64, i064);
    uint ok = cmpop(cc == Cond.lt ? Cond.gt : Cond.ugt, i64, n64, i064);
    foreach (ref q; checks[0 .. nchecks])
    {   // the iterations before the check fails
        const at = q.inv == none ? i064 : binop(Op.add, i64, q.inv, i064);
        ok = binop(Op.and, Ty.i32, ok, cmpop(Cond.ult, i64, at, q.len));
        if (q.inv == none && q.len == n64) continue;
        const left = binop(Op.sub, i64, q.len, at);
        const less = cmpop(Cond.ult, i64, left, T);
        T = isConst(less) ? (constVal(less) ? left : T) : emitRaw(Op.sel, i64, left, T, less);
    }
    ok = binop(Op.and, Ty.i32, ok, cmpop(Cond.uge, i64, T, konst(i64, step + 1)));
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
                const x0 = i064, x1 = binop(Op.add, i64, i064, T);
                good = binop(Op.or, Ty.i32, cmpop(Cond.ule, i64, end(as, streams[s], x1), end(at, streams[t], x0)),
                                            cmpop(Cond.ule, i64, end(at, streams[t], x1), end(as, streams[s], x0)));
            }
            ok = binop(Op.and, Ty.i32, ok, good);
        }
    }
    const okc = cmpop(Cond.ne, Ty.i32, ok, konst(Ty.i32, 0));
    const done = binop(Op.and, i64, binop(Op.sub, i64, T, konst(i64, 1)), konst(i64, ~cast(long)(step - 1)));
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
    startBlock(VP); endBlock();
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
    uint vaddr(uint s)
    {
        for (uint kk = 0; kk + 1 < addrOf.n; kk += 2) if (addrOf[kk] == s) return addrOf[kk + 1];
        const a = emitRaw(Op.add, i64, sbase[s], streams[s].scale == cscale ? vb : vh, 0);
        foreach (q; 0 .. nstreams)
            if (sbase[q] == sbase[s] && streams[q].scale == streams[s].scale) { addrOf.push(q); addrOf.push(a); }
        return a;
    }
    foreach (u; 0 .. UF)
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
            return vmap[x];
        }
        foreach (ref r; reds[0 .. nreds]) vmap[r.phi] = r.vphi[r.op == Op.fadd ? 0 : u];
        foreach (v; order[])
        {
            const Ins ii = ins[v];
            const(Ins)* i = &ii;
            if (!(i.fl & Flive)) continue;
            const op = i.op;
            if (op != Op.store && kind[v] != K.vec && kind[v] != K.ordered) continue;
            if (op == Op.nop || op == Op.copy || isVirtual(op) || op == Op.phi) continue;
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
                continue;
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
                    const x = vecOf(i.a, t), y = vecOf(i.b, t);
                    r = emitRaw(Op.sel, vty(t), x, y, vmap[resolve(i.c)]);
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
            if (r != none) vmap[v] = r;
        }
        foreach (ref r; reds[0 .. nreds]) close(r.vphi[r.op == Op.fadd ? 0 : u], r.op == Op.fadd ? r.acc : vmap[r.next]);
    }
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
        phiops[ins[r.phi].a + kP] = manualPhi(r.ty, S, r.init, total[ri]);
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
