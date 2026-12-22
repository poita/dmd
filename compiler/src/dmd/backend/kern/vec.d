/**
 * Kernel backend: loop vectoriser (4 lanes of 32 bits: NEON on AArch64, SSE2 on x86-64).
 *
 * An innermost loop that is an element-wise map vectorises: a counted loop i = i0 .. n step 1,
 * whose memory accesses are 4-byte loads and stores at base + 4*i (+ a constant), base invariant,
 * and whose other work is float arithmetic, int <-> float conversions and invariants, with no
 * calls, no other branches and no value used after the loop. It becomes
 *
 *     P:  ... jmp C
 *     C:  enough iterations (at least 5) and no two streams that a store is in overlap in part
 *         ? VP : S
 *     VP: the invariants in every lane; jmp VH
 *     VH: 4 iterations at once, while the byte offset has not reached that of nv; then S
 *     S:  i = i0 from C, nv from VH; jmp to the scalar loop, which does the rest (1 to 4 iterations)
 *
 * nv = i0 + ((n - i0 - 1) & ~3) leaves at least one iteration to the scalar loop, so that the
 * loop's exit is reached only from it, as before.
 *
 * Copyright: Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:   $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 */
module dmd.backend.kern.vec;

import dmd.backend.kern.ssa;

nothrow:

private __gshared
{
    Vec!ubyte inLoopB;      // per block: in the loop being looked at
    Vec!ubyte kind;         // per instruction of the loop: K
    Vec!uint vmap;          // per instruction: its vector value
    Vec!uint chain;         // the blocks of the loop, in order
    Vec!uint order;         // their instructions, in order
    Vec!uint dupOf;         // per instruction outside the loop: its value in every lane, made in VP
    Vec!uint addrOf;        // per base: the address in VH
    Stream[64] streams;
    uint nstreams;
}

private struct Stream { uint base; int off; bool store; }
private enum K : ubyte { outside, vec, control, index, addr }

/// Vectorises the loops that qualify. Returns whether there was one (the control flow graph is analyzed again)
/// Did the last vectorizeLoops() make vector instructions?
__gshared bool vectorised;

bool vectorizeLoops()
{
    vectorised = false;
    import core.stdc.stdlib : getenv;
    __gshared int off = -1;
    if (off < 0) off = getenv("DMD_KERN_NOVEC") !is null;
    if (off) return false;
    bool any = false;
    const nrpo = rpoList.n;
    foreach (ri; 0 .. nrpo)
    {
        const h = rpoList[ri];
        if (h >= B.n || B[h].loop != h || loopEnd[h] == none) continue;
        if (tryVec(h)) any = true;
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

private bool tryVec(uint h)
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
        if (bb.term == Term.br) { latch = b; break; }
        if (bb.term != Term.jmp || bb.s0 == h) return false;
        b = bb.s0;
    }
    if (latch == none || loopEnd[h] - hb.rpo + 1 != chain.n) return false;
    const lb = &B[latch];
    if (lb.s0 != h && lb.s1 != h) return false;
    const exitB = lb.s0 == h ? lb.s1 : lb.s0;
    if (inLoopB[exitB]) return false;
    // the counter
    uint kP = none, kL = none, k = 0;
    for (uint e = hb.predHead; e != none; e = edges[e].next, k++)
    {
        if (edges[e].from == P) kP = k;
        else if (edges[e].from == latch) kL = k;
    }
    if (kP == none || kL == none) return false;
    uint iv = none;
    for (uint p = hb.phiHead; p != none; p = phiNext[p])
    {
        if (ins[p].op != Op.phi || !(ins[p].fl & Flive)) continue;
        if (iv != none) return false;
        iv = p;
    }
    if (iv == none || ins[iv].ty != Ty.i64 || ins[iv].b != 2) return false;
    const i0 = resolve(phiops[ins[iv].a + kP]), inc = resolve(phiops[ins[iv].a + kL]);
    if (inc == none || ins[inc].op != Op.add || ins[inc].ty != Ty.i64 || resolve(ins[inc].a) != iv) return false;
    const one = resolve(ins[inc].b);
    if (!isConst(one) || constVal(one) != 1 || !inLoopB[blockOf[inc]]) return false;
    // the test: on while inc < n (or inc != n)
    const c = resolve(lb.cond);
    if (c == none || ins[c].op != Op.cmp || ins[c].ty != Ty.i64 || !inLoopB[blockOf[c]]) return false;
    Cond cc = cast(Cond)(ins[c].c & 15);
    uint n;
    if (resolve(ins[c].a) == inc) n = resolve(ins[c].b);
    else if (resolve(ins[c].b) == inc) { n = resolve(ins[c].a); cc = condSwap(cc); }
    else return false;
    if (lb.s0 != h) cc = condNot(cc);
    if (cc != Cond.ult && cc != Cond.lt && cc != Cond.ne) return false;
    if (!definedOutside(n) || !definedOutside(i0)) return false;

    // ---- what each instruction of the loop is
    kind.setLen(ins.n); vmap.setLen(ins.n);
    nstreams = 0;
    uint count = 0;
    bool addStream(uint base, int off, bool st)
    {
        foreach (s; 0 .. nstreams)
            if (streams[s].base == base && streams[s].off == off) { streams[s].store |= st; return true; }
        if (nstreams == streams.length) return false;
        streams[nstreams++] = Stream(base, off, st);
        return true;
    }
    // first: every instruction of the loop, as not yet known
    // the instructions of the loop in order: each block's own, then what was hoisted to its end (if-conversion)
    order.n = 0;
    foreach (bi; chain[])
    {
        foreach (v; B[bi].first .. B[bi].last)
            if (blockOf[v] == bi && !(ins[v].fl & Fhoisted)) { kind[v] = K.outside; order.push(v); }
        for (uint hh = B[bi].hoistHead; hh != none; hh = hoistNext[hh]) { kind[hh] = K.outside; order.push(hh); }
    }
    kind[iv] = K.control; kind[inc] = K.control; kind[c] = K.control;
    bool isVecOperand(uint x) { x = resolve(x); return definedOutside(x) ? true : kind[x] == K.vec; }
    {
        foreach (v; order[])
        {
            auto i = &ins[v];
            if (!(i.fl & Flive)) continue;
            const op = i.op;
            if (op == Op.nop || op == Op.copy || isVirtual(op) || op == Op.phi) continue;
            if (v == inc || v == c) continue;
            switch (op)
            {
                case Op.shl:
                    if (resolve(i.a) != iv || !isConst(resolve(i.b)) || constVal(resolve(i.b)) != 2) return false;
                    kind[v] = K.index;
                    break;
                case Op.add:
                {
                    const x = resolve(i.a), y = resolve(i.b);
                    if (!definedOutside(x) && kind[x] == K.index && definedOutside(y)) { }
                    else if (!definedOutside(y) && kind[y] == K.index && definedOutside(x)) { }
                    else return false;
                    if (i.ty != Ty.i64) return false;
                    kind[v] = K.addr;
                    break;
                }
                case Op.load: case Op.store:
                {
                    const a = resolve(i.a);
                    if (definedOutside(a) || kind[a] != K.addr) return false;
                    if (i.ty != Ty.f32 && i.ty != Ty.i32) return false;
                    if (op == Op.store && !isVecOperand(i.b)) return false;
                    const base = resolve(ins[a].a) != none && definedOutside(ins[a].a) ? resolve(ins[a].a) : resolve(ins[a].b);
                    if (!addStream(base, cast(int)i.c, op == Op.store)) return false;
                    if (op == Op.load) kind[v] = K.vec;
                    break;
                }
                case Op.fadd: case Op.fsub: case Op.fmul: case Op.fdiv:
                    if (i.ty != Ty.f32 || !isVecOperand(i.a) || !isVecOperand(i.b)) return false;
                    if (definedOutside(i.a) && ins[resolve(i.a)].ty != Ty.f32) return false;
                    if (definedOutside(i.b) && ins[resolve(i.b)].ty != Ty.f32) return false;
                    kind[v] = K.vec;
                    break;
                case Op.fneg: case Op.fabs: case Op.fsqrt:
                    if (i.ty != Ty.f32 || definedOutside(i.a) || kind[resolve(i.a)] != K.vec) return false;
                    kind[v] = K.vec;
                    break;
                case Op.i2f:
                    if (i.ty != Ty.f32 || i.c != 32 || definedOutside(i.a) || kind[resolve(i.a)] != K.vec || ins[resolve(i.a)].ty != Ty.i32) return false;
                    kind[v] = K.vec;
                    break;
                case Op.f2i:
                    if (i.ty != Ty.i32 || !(i.c & 1) || definedOutside(i.a) || kind[resolve(i.a)] != K.vec) return false;
                    kind[v] = K.vec;
                    break;
                default:
                    return false;
            }
            if (++count > 200) return false;
        }
    }
    if (count == 0) return false;
    // the counter is only counted and compared; addresses are only used by loads and stores
    // (checked by the operands above: only loads and stores take K.addr, only adds K.index);
    // nothing made in the loop is used outside it
    bool usedOutside = false;
    void chk(uint x)
    {
        x = resolve(x);
        if (x != none && x < kind.n && !isVirtual(ins[x].op) && blockOf[x] < inLoopB.n && inLoopB[blockOf[x]]) usedOutside = true;
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const ob = rpoList[ri];
        auto blk = &B[ob];
        if (inLoopB[ob]) continue;
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
            if (ins[p].op == Op.phi && (ins[p].fl & Flive))
                foreach (kk; 0 .. ins[p].b) chk(phiops[ins[p].a + kk]);
        void scan(uint v)
        {
            auto i = &ins[v];
            if (!(i.fl & Flive)) return;
            switch (i.op)
            {
                case Op.nop: case Op.copy: case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg:
                case Op.phi: case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap: break;
                case Op.call:
                    for (uint kk = 0; kk < i.b; kk += 2) chk(args[i.a + kk]);
                    if (!calls[i.c].sym) chk(calls[i.c].target);
                    break;
                case Op.sel: chk(i.a); chk(i.b); chk(i.c); break;
                case Op.load: chk(i.a); break;
                default: chk(i.a); if (hasB(i.op)) chk(i.b); break;
            }
        }
        foreach (v; blk.first .. blk.last) if (blockOf[v] == ob) scan(v);
        for (uint hh = blk.hoistHead; hh != none; hh = hoistNext[hh]) scan(hh);
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw) chk(blk.cond);
        if (blk.retHi != none) chk(blk.retHi);
        if (usedOutside) return false;
    }
    // in the loop, the vector values are used only by vector instructions (checked), and the counter
    // and the index only where allowed: look at every use of iv, inc and the index values
    {
        foreach (v; order[])
        {
            auto i = &ins[v];
            if (!(i.fl & Flive) || i.op == Op.nop || i.op == Op.copy || isVirtual(i.op) || i.op == Op.phi) continue;
            bool bad(uint x, bool asAddr)
            {
                x = resolve(x);
                if (x == none || definedOutside(x)) return false;
                if (x == iv) return !(i.op == Op.shl || v == inc);
                if (x == inc) return v != c;
                if (kind[x] == K.index) return i.op != Op.add;
                if (kind[x] == K.addr) return !asAddr;
                return false;
            }
            switch (i.op)
            {
                case Op.load: if (bad(i.a, true)) return false; break;
                case Op.store: if (bad(i.a, true) || bad(i.b, false)) return false; break;
                default:
                    if (bad(i.a, false)) return false;
                    if (hasB(i.op) && bad(i.b, false)) return false;
                    break;
            }
        }
    }
    // streams of the same base: their offsets are the same, or at least 4 elements apart
    foreach (s; 0 .. nstreams)
        foreach (t; s + 1 .. nstreams)
        {
            if (streams[s].base != streams[t].base || !(streams[s].store || streams[t].store)) continue;
            const d = streams[s].off - streams[t].off;
            if (d > -16 && d < 16) return false;
        }

    // ---- the vector loop
    const saveCur = cur;
    const C = newBlock(), VP = newBlock(), VH = newBlock(), S = newBlock();
    // C: the checks, and where the vector loop stops
    startBlock(C);
    const i64 = Ty.i64;
    const T = binop(Op.sub, i64, n, i0);
    uint ok = cmpop(cc == Cond.lt ? Cond.gt : Cond.ugt, i64, n, i0);
    ok = binop(Op.and, Ty.i32, ok, cmpop(Cond.uge, i64, T, konst(i64, 5)));
    uint streamAddr(uint s)
    {
        return streams[s].off ? binop(Op.add, i64, streams[s].base, konst(i64, streams[s].off)) : streams[s].base;
    }
    uint nchecks = 0;
    foreach (s; 0 .. nstreams)
    {
        foreach (t; 0 .. nstreams)
        {
            if (t == s || !streams[s].store || streams[t].base == streams[s].base) continue;
            if (streams[t].store && t < s) continue;       // (the pair is checked once)
            // the difference is 0, or at least 16 bytes either way
            const d = binop(Op.sub, i64, streamAddr(s), streamAddr(t));
            const far = cmpop(Cond.ugt, i64, binop(Op.add, i64, d, konst(i64, 15)), konst(i64, 30));
            const same = cmpop(Cond.eq, i64, d, konst(i64, 0));
            ok = binop(Op.and, Ty.i32, ok, binop(Op.or, Ty.i32, far, same));
            nchecks++;
        }
    }
    const okc = cmpop(Cond.ne, Ty.i32, ok, konst(Ty.i32, 0));
    const nv = binop(Op.add, i64, i0, binop(Op.and, i64, binop(Op.sub, i64, T, konst(i64, 1)), konst(i64, ~3L)));
    const vb0 = binop(Op.shl, i64, i0, konst(i64, 2));
    const vbe = binop(Op.shl, i64, nv, konst(i64, 2));
    endBlock();
    // VP: the invariants in every lane, made while the body is made: they go on VP's list of hoisted instructions
    startBlock(VP); endBlock();
    hoistNext.setLen(ins.n + 1024);
    dupOf.n = 0;
    uint vecOf(uint x)
    {
        x = resolve(x);
        if (!definedOutside(x)) return vmap[x];
        for (uint kk = 0; kk + 1 < dupOf.n; kk += 2) if (dupOf[kk] == x) return dupOf[kk + 1];
        const d = emitRaw(Op.vdup, Ty.v4, x, 0, 0, Fhoisted);
        blockOf[d] = VP;
        hoistNext.setLen(ins.n + 1024);
        hoistNext[d] = none;
        if (B[VP].hoistTail == none) B[VP].hoistHead = d; else hoistNext[B[VP].hoistTail] = d;
        B[VP].hoistTail = d;
        dupOf.push(x); dupOf.push(d);
        return d;
    }
    // VH: the body, 4 lanes at a time
    addEdge(VP, VH);
    addEdge(VH, VH);
    startBlock(VH);
    // the byte offset: from VP vb0, around the loop vb1 (the newest edge, VH -> VH, is first)
    const vbOps = phiops.n; phiops.push(none); phiops.push(vb0);
    const vb = emitRaw(Op.phi, i64, vbOps, 2, 0);
    phiNext.setLen(ins.n);
    phiNext[vb] = B[VH].phiHead; B[VH].phiHead = vb;
    addrOf.n = 0;
    uint vaddr(uint base)
    {
        for (uint kk = 0; kk + 1 < addrOf.n; kk += 2) if (addrOf[kk] == base) return addrOf[kk + 1];
        const a = emitRaw(Op.add, i64, base, vb, 0);
        addrOf.push(base); addrOf.push(a);
        return a;
    }
    {
        foreach (v; order[])
        {
            const Ins ii = ins[v];
            const(Ins)* i = &ii;
            if (!(i.fl & Flive)) continue;
            const op = i.op;
            if (op != Op.load && op != Op.store && kind[v] != K.vec) continue;
            uint r;
            switch (op)
            {
                case Op.load:
                case Op.store:
                {
                    const a = resolve(i.a);
                    const base = resolve(ins[a].a) != none && definedOutside(ins[a].a) ? resolve(ins[a].a) : resolve(ins[a].b);
                    const va = vaddr(base);
                    if (op == Op.load) r = emitRaw(Op.load, Ty.v4, va, i.b, i.c);
                    else { const val = vecOf(i.b); emitRaw(Op.store, Ty.v4, va, val, i.c); r = none; }
                    break;
                }
                case Op.fadd: case Op.fsub: case Op.fmul: case Op.fdiv:
                {
                    const x = vecOf(i.a), y = vecOf(i.b);
                    r = emitRaw(op, Ty.v4, x, y, 0);
                    break;
                }
                case Op.fneg: case Op.fabs: case Op.fsqrt: case Op.i2f: case Op.f2i:
                {
                    const x = vecOf(i.a);
                    r = emitRaw(op, Ty.v4, x, 0, op == Op.f2i ? (i.c & 2) : 0);
                    break;
                }
                default: assert(0);
            }
            if (r != none) vmap[v] = r;
        }
    }
    const vb1 = emitRaw(Op.add, i64, vb, konst(i64, 16), 0);
    const again = emitRaw(Op.cmp, i64, vb1, vbe, Cond.ne);
    endBlock();
    phiops[vbOps] = vb1;
    // S: where the scalar loop starts
    addEdge(C, S);
    addEdge(VH, S);
    const si = manualPhi(i64, S, i0, nv);
    // control flow
    B[C].term = Term.br; B[C].cond = okc; B[C].s0 = VP; B[C].s1 = S;
    addEdge(C, VP);
    B[VP].term = Term.jmp; B[VP].s0 = VH;
    B[VH].term = Term.br; B[VH].cond = again; B[VH].s0 = VH; B[VH].s1 = S;
    B[S].term = Term.jmp; B[S].s0 = h;
    const uint[4] nbs = [C, VP, VH, S];
    foreach (nb; nbs) { B[nb].sealed = true; B[nb].memEpoch = B[P].memEpoch; B[nb].reach = true; }
    B[P].s0 = C;
    addEdge(P, C);
    for (uint e = B[h].predHead; e != none; e = edges[e].next) if (edges[e].from == P) { edges[e].from = S; break; }
    phiops[ins[iv].a + kP] = si;
    cur = saveCur;
    return true;
}
