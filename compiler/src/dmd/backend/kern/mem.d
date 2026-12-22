/**
 * Kernel backend: optimizations of loads and stores.
 *
 * Copyright: Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:   $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 */
module dmd.backend.kern.mem;

import dmd.backend.kern.ssa;

nothrow:

private __gshared
{
    Vec!uint stores, loads;     // of the loop being looked at
    Vec!uint outVal;            // per block of the loop: what the location holds at its end
    Vec!uint pending;           // phis whose operands are to be filled in
    Vec!ubyte inLoopB;          // per block: in the loop being looked at
}

private struct Loc { uint base; int off; ubyte ty; }
private Loc locOf(uint v) { return Loc(resolve(ins[v].a), cast(int)ins[v].c, ins[v].ty); }

/* What a loop both reads and writes at one address, like a member of `this`, is carried around the
 * loop in a phi: its loads become the value stored last. The stores stay. The loop may not have calls,
 * and none of its other stores may write there.
 */
bool carryLoads()
{
    bool any = false;
    const nrpo = rpoList.n;
    foreach (ri; 0 .. nrpo)
    {
        const h = rpoList[ri];
        if (B[h].loop != h || preheader[h] == none || loopEnd[h] == none) continue;
        if (carryLoop(h)) any = true;
    }
    return any;
}

private bool carryLoop(uint h)
{
    stores.n = 0; loads.n = 0;
    inLoopB.setLen(B.n);
    const r0 = B[h].rpo, r1 = loopEnd[h] + 1;
    uint size = 0;
    // (cheap things first: most loops write nothing, or have calls)
    bool writes = false;
    foreach (ri; r0 .. r1)
    {
        auto b = &B[rpoList[ri]];
        if (b.memEpoch) writes = true;
        size += b.last - b.first;
    }
    if (!writes || size > 2000) return false;
    foreach (ri; r0 .. r1)
    {
        const bi = rpoList[ri];
        uint L = B[bi].loop;
        while (L != none && L != h) L = loopParent[L];
        inLoopB[bi] = L == h;
        if (L != h) continue;
        auto b = &B[bi];
        uint n = 0;
        foreach (v; b.first .. b.last)
        {
            const op = ins[v].op;
            if (blockOf[v] != bi) continue;
            if (op == Op.call || op == Op.memcpy || op == Op.tlsaddr) return false;
            if (op == Op.store) { stores.push(v); n++; }
            else if (op == Op.load) loads.push(v);
        }
        if (n != b.memEpoch || stores.n > 32) return false;         // (a volatile access)
    }
    if (loads.n == 0) return false;
    bool outside(uint v) { return v != none && (isVirtual(ins[v].op) || blockOf[v] >= B.n || B[blockOf[v]].rpo < r0 || B[blockOf[v]].rpo >= r1 || !inLoopB[blockOf[v]]); }
    bool any = false;
    uint made = 0;
    foreach (n, s; stores[])
    {
        const l = locOf(s);
        if (l.ty == Ty.none || isVec(l.ty) || !outside(l.base)) continue;
        const sz = tyBytes(l.ty);
        bool ok = true;
        foreach (m, t; stores[])
        {
            if (t == s) continue;
            const o = locOf(t);
            if (o == l) { if (m < n) { ok = false; break; } continue; }       // (looked at already)
            if (mayAlias(l.base, l.off, sz, o.base, o.off, tyBytes(o.ty))) { ok = false; break; }
        }
        if (!ok) continue;
        uint nl = 0;
        foreach (t; loads[]) if (ins[t].op == Op.load && locOf(t) == l) nl++;
        if (nl == 0 || !readable(h, l)) continue;
        carry(h, l);
        any = true;
        if (++made == 6) break;
    }
    return any;
}

/* Can the location be read before the loop, whether the loop does or not? It can if on every way to
 * the loop, or at its start, there is an access to it, or to both what is before and what is behind it
 * on the same page, and no call since, which may have released the memory
 */
private bool readable(uint h, Loc l)
{
    if (ins[l.base].op == Op.frameaddr) return true;
    bool low = false, high = false;
    const end = cast(long)l.off + tyBytes(l.ty);
    uint b = h, budget = 40;
    while (true)
    {
        foreach_reverse (v; B[b].first .. B[b].last)
        {
            const op = ins[v].op;
            if (blockOf[v] != b) continue;
            if (op == Op.call) return false;
            if (op != Op.load && op != Op.store) continue;
            const o = locOf(v);
            if (o.base != l.base || o.off - l.off > 2000 || l.off - o.off > 2000) continue;
            if (o.off <= l.off) low = true;
            if (cast(long)o.off + tyBytes(o.ty) >= end) high = true;
            if (low && high) return true;
        }
        const d = B[b].idom;
        if (d == b || d == none) return false;
        // what can run between the two: the loop itself has no calls
        const to = b == h || loopEnd[b] == none || B[b].loop != b ? B[b].rpo : loopEnd[b] + 1;
        foreach (ri; B[d].rpo + 1 .. to)
        {
            if (budget-- == 0) return false;
            const m = rpoList[ri];
            foreach (v; B[m].first .. B[m].last) if (ins[v].op == Op.call) return false;
        }
        if (budget-- == 0) return false;
        b = d;
    }
}

private void carry(uint h, Loc l)
{
    const saveCur = cur;
    const pre = preheader[h];
    cur = pre;
    const n0 = ins.n;
    const first = emitRaw(Op.load, l.ty, l.base, B[pre].memEpoch, cast(uint)l.off, Fpinned);
    appendHoisted(n0, pre);
    outVal.setLen(B.n);
    pending.n = 0;
    uint newPhi(uint b)
    {
        cur = b;
        const at = phiops.n, n = B[b].npred;
        foreach (k; 0 .. n) phiops.push(none);
        const p = emitRaw(Op.phi, l.ty, at, n, 0);
        phiNext.setLen(ins.n);
        phiNext[p] = B[b].phiHead; B[b].phiHead = p;
        pending.push(p);
        return p;
    }
    foreach (ri; B[h].rpo .. loopEnd[h] + 1)
    {
        const b = rpoList[ri];
        if (!inLoopB[b]) continue;
        uint val = none;
        if (b != h)
        {   // the same value from every block before it, if they are known yet
            for (uint e = B[b].predHead; e != none; e = edges[e].next)
            {
                const f = edges[e].from;
                const o = B[f].rpo < ri && B[f].reach ? outVal[f] : none;
                if (o == none || (val != none && o != val)) { val = none; break; }
                val = o;
            }
        }
        if (val == none) val = newPhi(b);
        foreach (v; B[b].first .. B[b].last)
        {
            if (blockOf[v] != b) continue;
            if (ins[v].op == Op.load && locOf(v) == l) { ins[v].op = Op.copy; ins[v].a = val; ins[v].fl &= cast(ushort) ~cast(int) Fpinned; }
            else if (ins[v].op == Op.store && locOf(v) == l) val = resolve(ins[v].b);
        }
        outVal[b] = val;
    }
    foreach (p; pending[])
    {
        const b = blockOf[p];
        uint k = 0;
        for (uint e = B[b].predHead; e != none; e = edges[e].next, k++)
        {
            const f = edges[e].from;
            phiops[ins[p].a + k] = b == h && f == pre ? first : outVal[f];
        }
    }
    cur = saveCur;
}

/// Removes stores to what is stored to again before anything can read it, within a block
void deadStores()
{
    static struct Next { uint base; int off; uint size; }
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto b = &B[bi];
        if (b.memEpoch < 2) continue;
        Next[8] next = void;
        uint n = 0;
        foreach_reverse (v; b.first .. b.last)
        {
            auto i = &ins[v];
            if (blockOf[v] != bi) continue;
            switch (i.op)
            {
                case Op.store:
                {
                    const l = locOf(v);
                    const sz = isVec(l.ty) ? 16 : tyBytes(l.ty);
                    if (i.fl & Fvolatile) { n = 0; break; }
                    bool dead = false;
                    foreach (ref q; next[0 .. n])
                        if (q.base == l.base && q.off <= l.off && q.off + cast(long)q.size >= l.off + cast(long)sz) dead = true;
                    if (dead) { i.op = Op.nop; i.ty = Ty.none; i.a = i.b = i.c = 0; i.fl = 0; break; }
                    if (n < next.length) next[n++] = Next(l.base, l.off, sz);
                    break;
                }
                case Op.load:
                {
                    const l = locOf(v);
                    const sz = isVec(l.ty) ? 16 : tyBytes(l.ty);
                    uint m = 0;
                    foreach (q; next[0 .. n]) if (!mayAlias(l.base, l.off, sz, q.base, q.off, q.size)) next[m++] = q;
                    n = m;
                    break;
                }
                case Op.call: case Op.memcpy: case Op.tlsaddr: case Op.trap:
                    n = 0;
                    break;
                default: break;
            }
        }
    }
}
