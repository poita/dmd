/**
 * Backend kernel: loops that run a small, known number of times are replaced by that
 * many copies of their body.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/kern/unroll.d, backend/kern/unroll.d)
 */

module dmd.backend.kern.unroll;

import dmd.backend.kern.ssa;
import dmd.backend.cc : funcsym_p;
import core.stdc.stdio : printf;

nothrow:

private __gshared
{
    Vec!uint loopBlocks;    // the blocks of the loop, the header first, in reverse postorder
    Vec!uint vmap;          // per instruction: its value in the copy being made
    Vec!uint bmap;          // per block: its copy
    Vec!uint backVals;      // per phi of the header (in list order): the value from the latch
    Vec!uint headPhis;
    Vec!uint curVals;       // the values of the header phis in the copy being made
    Vec!ubyte inLoop;       // per block
    Vec!uint predTmp;
}

__gshared uint unrollMaxTrips = 16;    // DMD_KERN_UNROLLTRIPS
__gshared uint unrollMaxIns = 512;      // DMD_KERN_UNROLLINS
__gshared bool unrollNoDiscount;        // DMD_KERN_UNROLLNODISC: count what folds once the counter is constant
shared static this()
{
    import core.stdc.stdlib : getenv, atoi;
    if (auto e = getenv("DMD_KERN_UNROLLTRIPS")) unrollMaxTrips = atoi(e);
    if (auto e = getenv("DMD_KERN_UNROLLINS")) unrollMaxIns = atoi(e);
    unrollNoDiscount = getenv("DMD_KERN_UNROLLNODISC") !is null;
}
private __gshared Vec!ubyte counterOnly;   // per instruction: its value depends on the loop counter and constants alone
enum unrollMaxBlocks = 64;

/// The value of v in the copy being made
private uint m(uint v)
{
    while (v != none)
    {
        if (v < vmap.n && vmap[v] != none) return vmap[v];
        if (ins[v].op != Op.copy) break;
        v = ins[v].a;
    }
    return v;
}

/// Evaluates a comparison of constants of type ty
private bool evalCmp(Cond c, ubyte ty, ulong a, ulong b)
{
    const bits = 8u << (ty & 3);
    if (bits < 64) { a &= (1UL << bits) - 1; b &= (1UL << bits) - 1; }
    long sa = cast(long)a, sb = cast(long)b;
    if (bits < 64) { sa = cast(long)(a << (64 - bits)) >> (64 - bits); sb = cast(long)(b << (64 - bits)) >> (64 - bits); }
    final switch (c)
    {
        case Cond.eq: return a == b;
        case Cond.ne: return a != b;
        case Cond.lt: return sa < sb;
        case Cond.le: return sa <= sb;
        case Cond.gt: return sa > sb;
        case Cond.ge: return sa >= sb;
        case Cond.ult: return a < b;
        case Cond.ule: return a <= b;
        case Cond.ugt: return a > b;
        case Cond.uge: return a >= b;
    }
}

/// Copies instruction v into the current block, with its operands as they are in the copy being made
private void copyIns(uint v)
{
    Ins i = ins[v];
    uint w;
    switch (i.op)
    {
        case Op.nop: case Op.phi:
            return;
        case Op.copy:
            /* nothing: m() follows a copy when it is used. Its value may be made later in the copy
             * being made (the result of a call that was inlined, made in the body's blocks after the
             * block of the call), so it cannot be looked up here
             */
            return;
        case Op.konst: case Op.frameaddr: case Op.globaddr:
            return;                 // the same value wherever it is
        case Op.add: case Op.sub: case Op.mul: case Op.and: case Op.or: case Op.xor:
        case Op.shl: case Op.shr: case Op.sar: case Op.sdiv: case Op.udiv: case Op.smod: case Op.umod:
            w = binop(i.op, i.ty, m(i.a), m(i.b));
            break;
        case Op.cmp:
            w = cmpop(cast(Cond)i.c, i.ty, m(i.a), m(i.b));
            break;
        case Op.sext: case Op.zext:
            w = ext(i.op, i.ty, m(i.a), i.c);
            break;
        case Op.call:
        {
            const first = args.n;
            for (uint n = 0; n < i.b; n += 2)
            {
                const a = m(args[i.a + n]);
                const loc = args[i.a + n + 1];
                args.push(a);
                args.push(loc);
            }
            CallInfo c = calls[i.c];
            if (!c.sym) c.target = m(c.target);
            const ci = calls.push(c);
            w = emitRaw(Op.call, i.ty, first, i.b, ci, i.fl);
            break;
        }
        case Op.tlsaddr: case Op.trap:
            w = emitRaw(i.op, i.ty, i.a, i.b, i.c, i.fl);
            break;
        case Op.sel:
            w = emitRaw(i.op, i.ty, m(i.a), m(i.b), m(i.c), i.fl);
            break;
        default:
            if (isPureOp(i.op))
                w = pure_(i.op, i.ty, m(i.a), hasB(i.op) ? m(i.b) : i.b, i.c);
            else
                w = emitRaw(i.op, i.ty, m(i.a), hasB(i.op) ? m(i.b) : i.b, i.c, i.fl);
            break;
    }
    vmap[v] = w;
}

/// Can instruction v be copied?
private bool copyable(uint v)
{
    switch (ins[v].op)
    {
        case Op.param: case Op.ehreg: case Op.kreg: case Op.greg:
            return false;
        default:
            return true;
    }
}

/* Unrolls the loop with header h if it has the shape
 *      h: k = phi(k0, k + s); ...; if (k < K) body else exit
 * with constants k0, s and K that make it run 1 to unrollMaxTrips times, and is small.
 * Returns: whether it did
 */
__gshared bool unrollLog;
private bool no(int why)
{
    if (unrollLog) { import core.stdc.stdio : printf; printf("unroll: no %d (%u blocks) %s\n", why, loopBlocks.n, funcsym_p.Sident.ptr); }
    return false;
}

private bool unroll(uint h)
{
    auto hb = &B[h];
    if (hb.term != Term.br || hb.npred != 2 || hb.hoistHead != none)
        return no(1);
    // the blocks of the loop
    loopBlocks.n = 0;
    loopBlocks.push(h);
    foreach (ri; hb.rpo + 1 .. rpoList.n)
    {
        const b = rpoList[ri];
        const l = B[b].loop;
        if (l == h) { loopBlocks.push(b); continue; }
        for (uint p = l; p != none; p = loopParent[p])
            if (p == h) return no(2);           // a loop inside
    }
    if (loopBlocks.n < 2 || loopBlocks.n > unrollMaxBlocks)
        return no(3);
    inLoop.setLen(B.n);
    foreach (b; 0 .. B.n) inLoop[b] = 0;
    foreach (k; 0 .. loopBlocks.n) inLoop[loopBlocks[k]] = 1;
    {   /* blocks where the body leaves the loop, reached only from the body (not from the header's exit),
         * that do not merge values (a return, the code before it): copied with the body, each copy with
         * the values of its time round. In reverse postorder a block comes after its predecessors.
         */
        const nl = loopBlocks.n;
        foreach (ri; hb.rpo + 1 .. rpoList.n)
        {
            const t = rpoList[ri];
            auto tb = &B[t];
            if (inLoop[t] || tb.npred == 0 || tb.hoistHead != none || tb.ghost != none ||
                (tb.term != Term.jmp && tb.term != Term.br && tb.term != Term.exit))
                continue;
            bool ok = true;
            for (uint e = tb.predHead; e != none && ok; e = edges[e].next)
            {
                const f = edges[e].from;
                if (B[f].reach && (!inLoop[f] || f == h)) ok = false;
            }
            for (uint p = tb.phiHead; p != none && ok; p = phiNext[p]) if (ins[p].op == Op.phi) ok = false;
            if (!ok) continue;
            foreach (s; 0 .. nsuccs(*tb)) if (succ(*tb, s) == h) ok = false;
            if (!ok || loopBlocks.n >= unrollMaxBlocks) continue;
            inLoop[t] = 1; loopBlocks.push(t);
        }
        // (a tail must not lead back into the body)
        foreach (k; nl .. loopBlocks.n)
        {
            auto tb = &B[loopBlocks[k]];
            foreach (s; 0 .. nsuccs(*tb))
            {
                const t = succ(*tb, s);
                if (inLoop[t] && B[t].rpo < B[loopBlocks[k]].rpo) return no(24);
            }
        }
    }
    const bodyOn0 = inLoop[hb.s0] != 0;
    const body_ = bodyOn0 ? hb.s0 : hb.s1, exit_ = bodyOn0 ? hb.s1 : hb.s0;
    if (!inLoop[body_] || inLoop[exit_] || body_ == h)
        return no(4);
    // the latch and the position of its edge
    uint latch = none, kLatch, kEntry, kk = 0;
    for (uint e = hb.predHead; e != none; e = edges[e].next, kk++)
    {
        if (inLoop[edges[e].from]) { if (latch != none) return no(5); latch = edges[e].from; kLatch = kk; }
        else kEntry = kk;
    }
    if (latch == none || latch == h)
        return no(6);
    // the condition
    const c = resolve(hb.cond);
    if (ins[c].op != Op.cmp || isFloat(ins[c].ty))
        return no(7);
    uint kv = resolve(ins[c].a), bound = resolve(ins[c].b);
    Cond cond = cast(Cond)ins[c].c;
    if (isConst(kv)) { const t = kv; kv = bound; bound = t; cond = condSwap(cond); }
    if (!isConst(bound) || ins[kv].op != Op.phi || blockOf[kv] != h || ins[kv].b != 2)
        return no(8);
    const k0 = resolve(phiops[ins[kv].a + kEntry]), kn = resolve(phiops[ins[kv].a + kLatch]);
    if (!isConst(k0) || (ins[kn].op != Op.add && ins[kn].op != Op.sub) || resolve(ins[kn].a) != kv ||
        !isConst(resolve(ins[kn].b)))
        return no(9);
    const ulong step = ins[kn].op == Op.add ? constVal(resolve(ins[kn].b)) : -constVal(resolve(ins[kn].b));
    uint trips = 0;
    for (ulong x = constVal(k0); evalCmp(cond, ins[c].ty, x, constVal(bound)) == bodyOn0; x += step)
        if (++trips > unrollMaxTrips)
            return no(10);
    if (trips == 0)
        return no(11);
    // size, and what cannot be copied
    uint count = 0;
    /* what depends on the counter and constants alone folds in each copy: such arithmetic, and loads
     * from immutable tables at such addresses, are not counted
     */
    counterOnly.setLen(ins.n);
    bool fixed(uint w)
    {
        w = resolve(w);
        return w == kv || isConst(w) || ins[w].op == Op.globaddr || (!inLoop[blockOf[w]] ? false : counterOnly[w] != 0);
    }
    bool table(uint w)
    {
        w = resolve(w);
        if (tableBytes(w)) return true;
        return ins[w].op == Op.add && (table(ins[w].a) || table(ins[w].b));
    }
    foreach (k; 0 .. loopBlocks.n)
    {
        const b = loopBlocks[k];
        auto blk = &B[b];
        if (blk.term == Term.inv || blk.term == Term.ret || blk.term == Term.retv || blk.term == Term.none ||
            blk.hoistHead != none || blk.ghost != none)
            return no(12);
        uint n = 0;
        foreach (v; blk.first .. blk.last)
        {
            if (blockOf[v] != b || ins[v].op == Op.nop || ins[v].op == Op.copy) continue;
            if (!copyable(v)) return no(13);
            const op = ins[v].op;
            counterOnly[v] = !unrollNoDiscount && op != Op.phi &&
                ((isPureOp(op) && fixed(ins[v].a) && (!hasB(op) || fixed(ins[v].b)) && (op != Op.sel || fixed(ins[v].c))) ||
                 (op == Op.load && fixed(ins[v].a) && table(ins[v].a)));
            if (!isVirtual(op) && !counterOnly[v]) n++;
        }
        if ((blk.term == Term.br || blk.term == Term.sw) && !(blk.term == Term.br && b != h && fixed(blk.cond))) n++;
        count += blk.term == Term.exit ? (n + 3) / 4 : n;   // (a failed check is out of the way)
        // where the body leaves the loop, each copy brings its own values to what is merged there
        if (b != h)
            foreach (s; 0 .. nsuccs(*blk))
            {
                const t = succ(*blk, s);
                if (inLoop[t]) continue;
                bool hasPhis = false;
                for (uint p = B[t].phiHead; p != none; p = phiNext[p])
                    if (ins[p].op == Op.phi) hasPhis = true;
                if (!hasPhis) continue;
                foreach (s2; 0 .. s)
                    if (succ(*blk, s2) == t) return no(14);     // (two edges to it)
            }
    }
    if (unrollLog && count * trips > unrollMaxIns) printf("  count %u trips %u nvar %u B.n %u\n", count, trips, nvar, B.n);
    if (count * trips > unrollMaxIns || cast(ulong)(B.n + (trips + 1) * loopBlocks.n) * nvar > (1 << 24))
        return no(15);
    // values of the loop used after it: those of the header only, where the exit leads
    bool usedOutsideOk(uint v, uint ub)
    {
        v = resolve(v);
        if (v == none || isVirtual(ins[v].op) || !inLoop[blockOf[v]]) return true;
        // (a use that is also reached by leaving the body would need the value of that time round)
        return blockOf[v] == h && B[exit_].npred == 1 && dominates(exit_, ub);
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        if (inLoop[b]) continue;
        auto blk = &B[b];
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            uint n = 0;
            for (uint e = blk.predHead; e != none; e = edges[e].next, n++)
            {
                const v = resolve(phiops[ins[p].a + n]);
                if (v == none || isVirtual(ins[v].op) || !inLoop[blockOf[v]]) continue;
                const from = edges[e].from;
                // over the exit edge of the header any of its values arrives; over an edge from the body
                // each copy brings its own
                // (a block after the exit passes on a value of the header as any use there would)
                if (from == h ? !(b == exit_ && blockOf[v] == h) : !inLoop[from] && !usedOutsideOk(v, from))
                {
                    if (unrollLog) printf("  phi %%%u in B%u gets %%%u of B%u from B%u (h B%u exit B%u)\n", p, b, v, blockOf[v], from, h, exit_);
                    return no(16);
                }
            }
        }
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            if (blockOf[v] != b) continue;
            switch (i.op)
            {
                case Op.nop: case Op.copy: case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg: case Op.phi:
                case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap:
                    break;
                case Op.call:
                    for (uint n = 0; n < i.b; n += 2)
                        if (!usedOutsideOk(args[i.a + n], b)) return no(17);
                    if (!calls[i.c].sym && !usedOutsideOk(calls[i.c].target, b)) return no(18);
                    break;
                default:
                    if (!usedOutsideOk(i.a, b)) { if (unrollLog) printf("  B%u %%%u op %d uses %%%u of B%u\n", b, v, i.op, resolve(i.a), blockOf[resolve(i.a)]); return no(19); }
                    if (hasB(i.op) && !usedOutsideOk(i.b, b)) return no(20);
                    if (i.op == Op.sel && !usedOutsideOk(i.c, b)) return no(21);
                    break;
            }
        }
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            if (!usedOutsideOk(blk.cond, b)) return no(22);
            if (blk.retHi != none && !usedOutsideOk(blk.retHi, b)) return no(23);
        }
    }

    // ---- the loop is unrolled
    headPhis.n = 0; backVals.n = 0;
    for (uint p = hb.phiHead; p != none; p = phiNext[p])
    {
        if (ins[p].op != Op.phi) continue;
        headPhis.push(p);
        backVals.push(resolve(phiops[ins[p].a + kLatch]));
    }
    const nins = ins.n, oldNb = B.n;
    vmap.setLen(nins);
    foreach (v; 0 .. nins) vmap[v] = none;
    bmap.setLen(B.n);
    // the first time round is the loop itself: entered once, its header goes on to the body
    removeEdge(latch, h);
    hb = &B[h];
    hb.term = Term.jmp; hb.s0 = body_;
    uint prevLatch = latch, firstCopy = none;
    const saveCur = cur;
    foreach (trip; 1 .. trips + 1)
    {
        const last = trip == trips;     // the copy of the header that leaves the loop
        // the values the header phis have this time: those the latch had the time before
        curVals.n = 0;
        foreach (k; 0 .. headPhis.n) curVals.push(m(backVals[k]));
        foreach (v; 0 .. nins) vmap[v] = none;
        foreach (k; 0 .. headPhis.n) vmap[headPhis[k]] = curVals[k];
        const nb = last ? 1 : loopBlocks.n;
        foreach (k; 0 .. nb) bmap[loopBlocks[k]] = newBlock();
        foreach (k; 0 .. nb)
        {
            const ob = loopBlocks[k], b = bmap[ob];
            startBlock(b);
            B[b].memEpoch = B[ob].memEpoch;
            B[b].sealed = true;
            // phis (not of the header) first, their operands once the block's predecessors are copied
            uint lastPhi = none;
            if (k)
                for (uint p = B[ob].phiHead; p != none; p = phiNext[p])
                {
                    if (ins[p].op != Op.phi) continue;
                    const first = phiops.n;
                    foreach (n; 0 .. ins[p].b) phiops.push(none);
                    const w = emitRaw(Op.phi, ins[p].ty, first, ins[p].b, 0);
                    phiNext.setLen(ins.n);
                    phiNext[w] = none;
                    if (lastPhi == none) B[b].phiHead = w; else phiNext[lastPhi] = w;
                    lastPhi = w;
                    vmap[p] = w;
                }
            foreach (v; B[ob].first .. B[ob].last)
                if (blockOf[v] == ob)
                    copyIns(v);
            endBlock();
        }
        // phi operands
        foreach (k; 1 .. nb)
        {
            const ob = loopBlocks[k];
            for (uint p = B[ob].phiHead; p != none; p = phiNext[p])
            {
                if (ins[p].op != Op.phi) continue;
                const w = vmap[p];
                foreach (n; 0 .. ins[p].b) phiops[ins[w].a + n] = m(phiops[ins[p].a + n]);
            }
        }
        // control flow
        const nh = bmap[h];
        // the latch of the time before goes to this header (the original latch is
        // redirected at the end: it is still the model for the copies)
        if (trip == 1) firstCopy = nh;
        else redirect(prevLatch, h, nh);
        addEdge(prevLatch, nh);
        if (last)
        {
            B[nh].term = Term.jmp; B[nh].s0 = exit_;
            // the exit is reached from this header now, with its values
            uint n = 0;
            for (uint e = B[exit_].predHead; e != none; e = edges[e].next, n++)
            {
                if (edges[e].from != h) continue;
                edges[e].from = nh;
                for (uint p = B[exit_].phiHead; p != none; p = phiNext[p])
                    if (ins[p].op == Op.phi) phiops[ins[p].a + n] = m(phiops[ins[p].a + n]);
                break;
            }
            break;
        }
        B[nh].term = Term.jmp; B[nh].s0 = bmap[body_];
        foreach (k; 1 .. nb)
        {
            const ob = loopBlocks[k], b = bmap[ob];
            auto o = &B[ob];
            auto n2 = &B[b];
            n2.term = o.term;
            // (the latch still names the header: the next time round, or the last copy, replaces it)
            uint target(uint t) { return t == h ? h : inLoop[t] ? bmap[t] : t; }
            switch (o.term)
            {
                case Term.jmp: n2.s0 = target(o.s0); break;
                case Term.br: n2.cond = m(o.cond); n2.s0 = target(o.s0); n2.s1 = target(o.s1); break;
                case Term.sw:
                {
                    const cnd = m(o.cond);
                    const first = swsucc.n;
                    foreach (n; 0 .. o.s1) { const t = target(swsucc[o.s0 + n]); const sv = swval[o.s0 + n]; swsucc.push(t); swval.push(sv); }
                    n2 = &B[b];
                    n2.cond = cnd; n2.s0 = first; n2.s1 = B[ob].s1;
                    break;
                }
                default: break;     // exit
            }
            // edges out of the loop
            n2 = &B[b];
            foreach (s; 0 .. nsuccs(*n2))
            {
                const t = succ(*n2, s);
                if (t != h && !inLoop[t] && !isCopyBlock(t, nb))
                {
                    // the phis there get an operand for the new edge, first as it is listed first
                    uint n = 0, e = B[t].predHead;
                    for (; e != none && edges[e].from != ob; e = edges[e].next) n++;
                    if (e != none)
                        for (uint p = B[t].phiHead; p != none; p = phiNext[p])
                        {
                            if (ins[p].op != Op.phi) continue;
                            const first = phiops.n, cnt = ins[p].b, old = ins[p].a;
                            phiops.push(m(phiops[old + n]));
                            foreach (q; 0 .. cnt) phiops.push(phiops[old + q]);
                            ins[p].a = first; ins[p].b = cnt + 1;
                        }
                    addEdge(b, t);
                    n2 = &B[b];
                }
            }
        }
        // the predecessors of the copies, listed in the order of the originals
        foreach (k; 1 .. nb)
        {
            const ob = loopBlocks[k];
            predTmp.n = 0;
            for (uint e = B[ob].predHead; e != none; e = edges[e].next) predTmp.push(edges[e].from);
            foreach_reverse (n; 0 .. predTmp.n) addEdge(bmap[predTmp[n]], bmap[ob]);
        }
        prevLatch = bmap[latch];
    }
    redirect(latch, h, firstCopy);
    // the values of the header used after the loop are those of its last copy
    void fix(ref uint v)
    {
        v = m(v);
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        if (inLoop[b]) continue;
        auto blk = &B[b];
        // (and those passed on to a phi by a block after the exit)
        {
            uint n = 0;
            for (uint e = blk.predHead; e != none; e = edges[e].next, n++)
            {
                const f = edges[e].from;
                if (f >= oldNb || inLoop[f]) continue;
                for (uint p = blk.phiHead; p != none; p = phiNext[p])
                    if (ins[p].op == Op.phi && p < nins) fix(phiops[ins[p].a + n]);
                blk = &B[b];
            }
        }
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            if (v >= nins || blockOf[v] != b) continue;
            switch (i.op)
            {
                case Op.nop: case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg: case Op.phi:
                case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap:
                    break;
                case Op.call:
                    for (uint n = 0; n < i.b; n += 2) fix(args[i.a + n]);
                    if (!calls[i.c].sym) fix(calls[i.c].target);
                    break;
                default:
                    fix(i.a);
                    if (hasB(i.op)) fix(i.b);
                    if (i.op == Op.sel) fix(i.c);
                    break;
            }
        }
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            fix(blk.cond);
            if (blk.retHi != none) fix(blk.retHi);
        }
    }
    cur = saveCur;
    return true;
}

/// The successors of block b that are `from` become `to`
private void redirect(uint b, uint from, uint to)
{
    auto lb = &B[b];
    if (lb.term == Term.sw || lb.term == Term.inv)
    {
        foreach (n; 0 .. lb.s1) if (swsucc[lb.s0 + n] == from) swsucc[lb.s0 + n] = to;
    }
    else
    {
        if (lb.s0 == from) lb.s0 = to;
        if (lb.term == Term.br && lb.s1 == from) lb.s1 = to;
    }
}

/// Is t one of the copies just made? (they are the last nb blocks)
private bool isCopyBlock(uint t, uint nb)
{
    return t >= B.n - nb;
}

/// Unrolls the loops that qualify (see `unroll`).
/// Returns: whether there was one: the control flow graph has to be analyzed again
bool unrollLoops()
{
    bool any = false;
    const n = rpoList.n;
    foreach_reverse (ri; 0 .. n)
    {
        const b = rpoList[ri];
        if (B[b].loop != b) continue;
        if (unroll(b))
        {
            any = true;
            break;          // the loop information is stale now
        }
    }
    return any;
}

private __gshared
{
    Vec!uint bodyPhi;       // per instruction of the header: the phi at the start of the body that stands for it
    Vec!uint exitPhi;       // and the one where the loop is left
}

/* The loop with header h, that tests at its top whether to go on,
 *      h: phis; if (c) body else exit      latch: jmp h
 * gets the test at its bottom: a copy of the header before the loop decides whether it is entered at all,
 *      g: if (c') ph else e    ph: jmp body    body: phis ...  latch: jmp h    h: if (c) body else e    e: jmp exit
 * which saves a jump each time round, and gives the loop a block before it (ph) that is only reached
 * when the body runs: what the body always does may be done there once.
 * Returns: whether it did
 */
private bool rotate(uint h)
{
    auto hb = &B[h];
    if (hb.term != Term.br || hb.npred != 2 || hb.hoistHead != none || hb.ghost != none)
        return false;
    inLoop.setLen(B.n);
    foreach (b; 0 .. B.n) inLoop[b] = 0;
    foreach (ri; hb.rpo .. loopEnd[h] + 1) inLoop[rpoList[ri]] = 1;
    const bodyOn0 = inLoop[hb.s0] != 0;
    const body_ = bodyOn0 ? hb.s0 : hb.s1, exit_ = bodyOn0 ? hb.s1 : hb.s0;
    if (!inLoop[body_] || inLoop[exit_] || body_ == h)
        return false;
    uint latch = none, from = none, kEntry, kLatch, kk = 0;
    for (uint e = hb.predHead; e != none; e = edges[e].next, kk++)
    {
        if (inLoop[edges[e].from]) { latch = edges[e].from; kLatch = kk; }
        else { from = edges[e].from; kEntry = kk; }
    }
    if (latch == none || from == none || latch == h || !B[from].reach)
        return false;
    // a latch that branches is the test of a loop that has it at its bottom already: only worth it
    // if the test at the top need not be done again then
    if (B[latch].term != Term.jmp && (B[latch].term != Term.br || !latchDecides(h, latch, kLatch, bodyOn0)))
        return false;
    if (B[body_].npred != 1)
        return false;
    for (uint p = B[body_].phiHead; p != none; p = phiNext[p])
        if (ins[p].op == Op.phi) return false;
    uint count = 0;
    foreach (v; hb.first .. hb.last)
    {
        if (blockOf[v] != h || ins[v].op == Op.nop || ins[v].op == Op.copy || ins[v].op == Op.phi) continue;
        if (!copyable(v) || ins[v].op == Op.call || ins[v].op == Op.callhi) return false;
        if (!isVirtual(ins[v].op)) count++;
    }
    if (count > 12 || cast(ulong)(B.n + 3) * nvar > (1 << 24))
        return false;
    const exitSingle = B[exit_].npred == 1;
    // is v a value of the header?
    bool ofHeader(uint v) { v = resolve(v); return v != none && !isVirtual(ins[v].op) && blockOf[v] == h; }
    /* where a use in block b (for an operand of a phi: the block it comes from) finds the value:
     * 0 as it is, 1 body, 2 exit, 3 nowhere. Found for every block at once, in reverse postorder:
     * a block the exit dominates has an immediate dominator that the exit dominates, or is the exit
     */
    whereOf.setLen(B.n);
    foreach (b; 0 .. B.n) whereOf[b] = 3;
    const exitRpo = B[exit_].rpo;
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        ubyte w;
        if (b == h) w = 0;
        else if (inLoop[b]) w = 1;
        else if (exitSingle && ri >= exitRpo && (b == exit_ || whereOf[B[b].idom] == 2)) w = 2;
        else if (b == exit_) w = 3;
        else if (ri > hb.rpo && B[b].idom != b && B[b].idom != h && whereOf[B[b].idom] == 1) w = 1;     // reached only through the body
        else
        {   // left from inside the body: all ways there come from the body
            w = 1;
            for (uint e = B[b].predHead; e != none; e = edges[e].next)
                if (B[edges[e].from].reach && (!inLoop[edges[e].from] || edges[e].from == h)) { w = 3; break; }
        }
        whereOf[b] = w;
    }
    uint where(uint b) { return whereOf[b]; }
    // can every use of the header's values be given its value?
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        if (b == h) continue;
        auto blk = &B[b];
        if (blk.hoistHead != none) return false;
        const wb = where(b);
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            uint n = 0;
            for (uint e = blk.predHead; e != none; e = edges[e].next, n++)
            {
                if (!ofHeader(phiops[ins[p].a + n])) continue;
                const pr = edges[e].from;
                if (pr == h) { if (b != exit_) return false; }
                else if (where(pr) == 3) return false;
            }
        }
        if (wb != 3 || ri < hb.rpo) continue;      // (what comes before the header uses its values in phis only)
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            if (blockOf[v] != b) continue;
            switch (i.op)
            {
                case Op.nop: case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg: case Op.phi:
                case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap:
                    break;
                case Op.call:
                    for (uint n = 0; n < i.b; n += 2)
                        if (ofHeader(args[i.a + n])) return false;
                    if (!calls[i.c].sym && ofHeader(calls[i.c].target)) return false;
                    break;
                default:
                    if (ofHeader(i.a)) return false;
                    if (hasB(i.op) && ofHeader(i.b)) return false;
                    if (i.op == Op.sel && ofHeader(i.c)) return false;
                    break;
            }
        }
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            if (ofHeader(blk.cond)) return false;
            if (blk.retHi != none && ofHeader(blk.retHi)) return false;
        }
    }

    // ---- the loop is rotated
    const nins = ins.n, oldNb = B.n;
    vmap.setLen(nins);
    foreach (v; 0 .. nins) vmap[v] = none;
    bodyPhi.setLen(nins); exitPhi.setLen(nins);
    for (uint p = hb.phiHead; p != none; p = phiNext[p])
        if (ins[p].op == Op.phi) vmap[p] = resolve(phiops[ins[p].a + kEntry]);
    const saveCur = cur;
    // the copy of the header that is the test before the loop
    const g = newBlock();
    startBlock(g);
    B[g].memEpoch = B[h].memEpoch;
    B[g].sealed = true;
    foreach (v; B[h].first .. B[h].last)
        if (blockOf[v] == h)
            copyIns(v);
    endBlock();
    const gcond = m(B[h].cond);
    const ph = newBlock(), ex = newBlock();
    startBlock(ph); endBlock();
    startBlock(ex); endBlock();
    B[ph].sealed = true; B[ex].sealed = true;
    foreach (v; 0 .. nins) { bodyPhi[v] = none; exitPhi[v] = none; }
    // control flow: h -> ex -> exit; from -> g -> ph -> body, g -> ex
    for (uint e = B[exit_].predHead; e != none; e = edges[e].next)
        if (edges[e].from == h) { edges[e].from = ex; break; }
    redirect(h, exit_, ex);
    addEdge(h, ex);
    B[ex].term = Term.jmp; B[ex].s0 = exit_;
    B[ph].term = Term.jmp; B[ph].s0 = body_;
    addEdge(ph, body_);
    B[g].term = Term.br; B[g].cond = gcond;
    B[g].s0 = bodyOn0 ? ph : ex; B[g].s1 = bodyOn0 ? ex : ph;
    addEdge(g, ph);
    addEdge(g, ex);
    // the value of the header's v for a use of kind w (see where)
    uint valueFor(uint x, uint w)
    {
        const v = resolve(x);
        if (v == none || v >= nins || isVirtual(ins[v].op) || blockOf[v] != h || w == 0) return x;
        const vg = vmap[v] == none ? v : vmap[v];
        if (w == 1)
        {
            if (bodyPhi[v] == none) bodyPhi[v] = manualPhi(ins[v].ty, body_, v, vg);
            return bodyPhi[v];
        }
        if (exitPhi[v] == none) exitPhi[v] = manualPhi(ins[v].ty, ex, v, vg);
        return exitPhi[v];
    }
    const nrpo = rpoList.n;
    const hrpo = B[h].rpo;
    foreach (ri; 0 .. nrpo)
    {
        const b = rpoList[ri];
        auto blk = &B[b];
        const wb = b == h ? 0 : where(b);
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi || p >= nins) continue;
            uint n = 0;
            for (uint e = blk.predHead; e != none; e = edges[e].next, n++)
            {
                const pr = edges[e].from;
                // (what came from the header to the exit comes from ex now)
                const w = pr == ex ? 2 : pr == h ? 0 : pr >= g ? 0 : where(pr);
                const nv = valueFor(phiops[ins[p].a + n], w);
                phiops[ins[p].a + n] = nv;
            }
        }
        if (b == h || ri < hrpo) continue;
        foreach (v; blk.first .. blk.last)
        {
            if (v >= nins || blockOf[v] != b) continue;
            switch (ins[v].op)
            {
                case Op.nop: case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg: case Op.phi:
                case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap:
                    break;
                case Op.call:
                {
                    const first = ins[v].a, cnt = ins[v].b, ci = ins[v].c;
                    for (uint n = 0; n < cnt; n += 2) { const nv = valueFor(args[first + n], wb); args[first + n] = nv; }
                    if (!calls[ci].sym) { const nv = valueFor(calls[ci].target, wb); calls[ci].target = nv; }
                    break;
                }
                default:
                {
                    const na = valueFor(ins[v].a, wb);
                    ins[v].a = na;
                    if (hasB(ins[v].op)) { const nb2 = valueFor(ins[v].b, wb); ins[v].b = nb2; }
                    if (ins[v].op == Op.sel) { const nc = valueFor(ins[v].c, wb); ins[v].c = nc; }
                    break;
                }
            }
        }
        if (B[b].term == Term.br || B[b].term == Term.retv || B[b].term == Term.sw)
        {
            const nc = valueFor(B[b].cond, wb);
            B[b].cond = nc;
            if (B[b].retHi != none) { const nh2 = valueFor(B[b].retHi, wb); B[b].retHi = nh2; }
        }
    }
    // the loop is entered through g; the header's phis are left with what the latch brings
    redirect(from, h, g);
    addEdge(from, g);
    removeEdge(from, h);
    cur = saveCur;
    return true;
}

/// Rotates a loop that qualifies (see `rotate`).
/// Returns: whether there was one: the control flow graph has to be analyzed again
bool rotateLoops(bool first)
{
    if (first) rotTried.n = 0;
    const n0 = rotTried.n;
    rotTried.setLen(B.n);
    foreach (k; n0 .. B.n) rotTried[k] = 0;
    /* Several loops are rotated before the control flow graph is analyzed again, in reverse postorder,
     * as long as what is known of a loop still holds: not the loops inside or around one that was
     * rotated, nor one next to a block made since. Those wait for the next round.
     */
    const nb0 = B.n;
    const nrpo = rpoList.n;
    uint done = 0, skipUntil = 0;
    foreach (ri; 0 .. nrpo)
    {
        const b = rpoList[ri];
        if (B[b].loop != b || rotTried[b]) continue;
        if (done)
        {
            if (ri <= skipUntil) continue;
            bool fresh = B[b].s0 >= nb0 || B[b].s1 >= nb0;
            for (uint e = B[b].predHead; e != none && !fresh; e = edges[e].next)
                fresh = edges[e].from >= nb0;
            if (fresh) continue;
        }
        rotTried[b] = 1;        // each header is looked at once: a rotated loop has its test at the bottom
        const outer = loopParent[b];
        const end = loopEnd[b];
        if (rotate(b))
        {
            for (uint L = outer, k = 0; L != none && k < 8; L = loopParent[L], k++) rotTried[L] = 0;    // may qualify now
            if (end > skipUntil) skipUntil = end;
            if (++done == 64) break;
        }
    }
    return done != 0;
}
private __gshared Vec!ubyte rotTried, whereOf;
