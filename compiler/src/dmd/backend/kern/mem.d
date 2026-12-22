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

struct Loc { uint base; int off; ubyte ty; }
private Loc locOf(uint v) @nogc { return Loc(resolve(ins[v].a), cast(int)ins[v].c, ins[v].ty); }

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
            if (overlap(l.base, l.off, sz, o.base, o.off, tyBytes(o.ty))) { ok = false; break; }
        }
        if (!ok) continue;
        uint nl = 0;
        foreach (t; loads[]) if (ins[t].op == Op.load && locOf(t) == l) nl++;
        if (nl == 0 || !readable(h, l)) continue;
        // is each stored value what a load of it gives?
        bool clean = true;
        foreach (t; stores[])
        {
            if (locOf(t) != l) continue;
            const x = resolve(ins[t].b);
            if (storedAsLoaded(x, l.ty)) continue;
            clean = false;
            if (isFloat(l.ty) || isFloat(ins[x].ty)) ok = false;
        }
        if (!ok) continue;
        carry(h, l, clean);
        any = true;
        if (++made == 6) break;
    }
    return any;
}

/* Can the location be read before the loop, whether the loop does or not? It can if on every way to
 * the loop, or at its start, there is an access to it, or to both what is before and what is behind it
 * on the same page, and no call since, which may have released the memory
 */
bool readable(uint h, Loc l) @nogc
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
            if (B[m].term == Term.exit) continue;       // (a failed check)
            foreach (v; B[m].first .. B[m].last) if (ins[v].op == Op.call) return false;
        }
        if (budget-- == 0) return false;
        b = d;
    }
}

/// Makes the load v the value x: with its upper bits cleared, as the load does, if they may not be
private void loadIs(uint v, uint x, bool clean)
{
    auto i = &ins[v];
    if (clean) { i.op = Op.copy; i.a = x; }
    else
    {
        const bits = tyBytes(i.ty) * 8;
        assert(bits < 64);
        i.op = Op.zext; i.a = x; i.b = 0; i.c = bits; i.ty = bits == 32 ? Ty.i64 : Ty.i32;
    }
    i.fl &= cast(ushort) ~cast(int) Fpinned;
}

private void carry(uint h, Loc l, bool clean)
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
            if (ins[v].op == Op.load && locOf(v) == l) loadIs(v, val, clean);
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

// ---------------------------------------------------------------- values from the time before

private __gshared
{
    Vec!uint passed;        // stores met by findBefore
}

private bool folds(uint x, uint h, uint k, out long c, int depth = 0)
{
    x = resolve(x);
    if (ins[x].op == Op.phi && blockOf[x] == h) x = resolve(phiops[ins[x].a + k]);
    if (isConst(x)) { c = constVal(x); return true; }
    long a, b;
    if (depth > 4 || ins[x].ty != Ty.i64 || (ins[x].op != Op.add && ins[x].op != Op.shl) ||
        !folds(ins[x].a, h, k, a, depth + 1) || !folds(ins[x].b, h, k, b, depth + 1)) return false;
    c = ins[x].op == Op.add ? a + b : a << (b & 63);
    return true;
}

/// Is y, computed in the loop with header h or before it, what x is once its phis of h have their k-th operands?
/// (k == none: is it the same value?)
private bool matches(uint x, uint y, uint h, uint k, int depth = 0)
{
    x = resolve(x); y = resolve(y);
    if (k != none && ins[x].op == Op.phi && blockOf[x] == h) return matches(phiops[ins[x].a + k], y, h, none, depth);
    if (k == none && x == y) return true;
    if (k != none)
    {   // (what folds once the phi is a constant: row[j] when j starts from 0)
        long c;
        if (folds(x, h, k, c)) return isConst(y) && constVal(y) == c;
        if (ins[x].op == Op.add && folds(ins[x].b, h, k, c) && c == 0) return matches(ins[x].a, y, h, k, depth + 1);
    }
    if (isConst(x)) return isConst(y) && constVal(x) == constVal(y);
    if (ins[x].op == Op.add || ins[x].op == Op.shl || ins[x].op == Op.sub || ins[x].op == Op.mul || ins[x].op == Op.zext || ins[x].op == Op.sext)
    {
        if (ins[x].op == ins[y].op && ins[x].ty == ins[y].ty && depth < 5 && matches(ins[x].a, ins[y].a, h, k, depth + 1) &&
            (hasB(ins[x].op) ? matches(ins[x].b, ins[y].b, h, k, depth + 1) : ins[x].c == ins[y].c))
            return true;
    }
    if (x != y) return false;
    return isVirtual(ins[x].op) || B[blockOf[x]].rpo < B[h].rpo && dominates(blockOf[x], h);
}

/// Goes back from the end of block b (or from instruction `at` in it) to block last, over all that may have run
/// in between. Returns: the load or store of what `load` reads next time (see matches), or none. With load == none:
/// last if there is no call, else none. The stores passed are in `passed`.
private uint findBefore(uint b, uint at, uint last, uint load, uint h, uint k)
{
    passed.n = 0;
    uint budget = 24;
    while (true)
    {
        for (uint v = at == none ? B[b].last : at; v-- > B[b].first; )
        {
            const op = ins[v].op;
            if (blockOf[v] != b) continue;
            if (op == Op.call || op == Op.memcpy) return none;
            if (op != Op.store && op != Op.load) continue;
            if (load != none && ins[v].ty == ins[load].ty && ins[v].c == ins[load].c && v != load && matches(ins[load].a, ins[v].a, h, k)) return v;
            if (op == Op.store) { if (passed.n == 16) return none; passed.push(v); }
        }
        at = none;
        if (b == last) return load == none ? last : none;
        const d = B[b].idom;
        if (d == b || d == none || B[b].memEpoch != countStores(b)) return none;
        const to = B[b].loop == b && b != h && loopEnd[b] != none ? loopEnd[b] + 1 : B[b].rpo;
        foreach (ri; B[d].rpo + 1 .. to)
        {
            if (budget-- == 0) return none;
            const m = rpoList[ri];
            if (B[m].term == Term.exit) continue;       // (a failed check)
            foreach (v; B[m].first .. B[m].last)
            {
                const op = ins[v].op;
                if (op == Op.call || op == Op.memcpy) return none;
                if (op == Op.store) { if (passed.n == 16) return none; passed.push(v); }
            }
            if (B[m].memEpoch != countStores(m)) return none;
        }
        if (budget-- == 0) return none;
        b = d;
    }
}

/// (a block with more epochs than stores has an access that must stay as it is)
private uint countStores(uint b)
{
    uint n = 0;
    if (B[b].memEpoch) foreach (v; B[b].first .. B[b].last) if (blockOf[v] == b && ins[v].op == Op.store) n++;
    return n;
}

private bool passedClobber(uint v)
{
    const base = resolve(ins[v].a);
    foreach (s; passed[])
        if (overlap(base, cast(int)ins[v].c, tyBytes(ins[v].ty), resolve(ins[s].a), cast(int)ins[s].c, tyBytes(ins[s].ty))) return true;
    return false;
}

/* A loop that loads what it stored (or loaded) the time before, at a place that moves along
 *      row[j + 1] = f(row[j]);
 * keeps the value in a register, where the first value is known when the loop is entered, or can be loaded
 * there as the loop does it first thing. A value that was loaded before is kept only where the loop has other
 * ways out than its test: it might be done four at a time otherwise.
 * Returns: whether there was one
 */
bool keepFromBefore()
{
    bool any = false;
    foreach (ri; 0 .. rpoList.n)
    {
        const h = rpoList[ri];
        if (B[h].loop != h || B[h].npred != 2 || loopEnd[h] == none || loopEnd[h] - ri > 24 || B[h].phiHead == none) continue;
        uint kLatch = none, kEntry = none, latch, from, k = 0;
        for (uint e = B[h].predHead; e != none; e = edges[e].next, k++)
        {
            const f = edges[e].from;
            if (!B[f].reach) continue;
            if (B[f].rpo >= ri) { kLatch = k; latch = f; } else { kEntry = k; from = f; }
        }
        if (kLatch == none || kEntry == none || !dominates(h, latch)) continue;
        uint made = 0, exits = 0;
        foreach (r2; ri .. loopEnd[h] + 1)
        {
            const b = rpoList[r2];
            foreach (s; 0 .. nsuccs(B[b]))
            {
                const t = succ(B[b], s);
                if ((B[t].rpo < ri || B[t].rpo > loopEnd[h]) && B[t].term != Term.exit) exits++;
            }
        }
        foreach (r2; ri .. loopEnd[h] + 1)
        {
            const b = rpoList[r2];
            if (B[b].loop != h || !dominates(b, latch)) continue;
            foreach (v; B[b].first .. B[b].last)
            {
                if (made == 4 || ins[v].op != Op.load || blockOf[v] != b || isVec(ins[v].ty) || (ins[v].fl & Fvolatile)) continue;
                // (does the address move with a phi of the loop?)
                if (matches(ins[v].a, ins[v].a, h, none) && matches(ins[v].a, ins[v].a, h, kLatch)) continue;
                const w = findBefore(latch, none, h, v, h, kLatch);
                if (w == none || (ins[w].op == Op.load && exits < 2) || (ins[w].fl & Fvolatile) || passedClobber(w)) continue;
                if (findBefore(b, v, h, none, h, none) == none || passedClobber(v)) continue;
                uint first = none;
                const e = findBefore(from, none, none, v, h, kEntry);
                if (e != none && !(ins[e].fl & Fvolatile) && !passedClobber(e)) first = ins[e].op == Op.store ? resolve(ins[e].b) : e;
                else if (b == h && B[from].term == Term.jmp)
                {
                    const saveCur = cur;
                    cur = from;
                    const n0 = ins.n;
                    uint make(uint x)
                    {
                        x = resolve(x);
                        if (ins[x].op == Op.phi && blockOf[x] == h) return resolve(phiops[ins[x].a + kEntry]);
                        if (isVirtual(ins[x].op) || blockOf[x] != h && dominates(blockOf[x], from)) return x;
                        const i = ins[x];
                        if (i.op == Op.zext || i.op == Op.sext) return ext(i.op, i.ty, make(i.a), i.c);
                        const a = make(i.a);
                        return binop(i.op, i.ty, a, make(i.b));
                    }
                    if (!canMake(ins[v].a, h, from, 0)) { cur = saveCur; continue; }
                    const addr = make(ins[v].a);
                    first = emitRaw(Op.load, ins[v].ty, addr, B[from].memEpoch, ins[v].c, Fpinned);
                    appendHoisted(n0, from);
                    cur = saveCur;
                }
                if (first == none) continue;
                const again = ins[w].op == Op.store ? resolve(ins[w].b) : w;
                const clean = storedAsLoaded(first, ins[v].ty) && storedAsLoaded(again, ins[v].ty);
                if (!clean && (isFloat(ins[v].ty) || isFloat(ins[first].ty) || isFloat(ins[again].ty))) continue;
                const saveCur = cur;
                cur = h;
                const at = phiops.n;
                foreach (n; 0 .. 2) phiops.push(n == kEntry ? first : again);
                const p = emitRaw(Op.phi, ins[v].ty, at, 2, 0);
                cur = saveCur;
                phiNext.setLen(ins.n);
                phiNext[p] = B[h].phiHead; B[h].phiHead = p;
                loadIs(v, p, clean);
                made++;
                any = true;
            }
        }
    }
    return any;
}

private bool canMake(uint x, uint h, uint from, int depth)
{
    x = resolve(x);
    if (ins[x].op == Op.phi && blockOf[x] == h || isVirtual(ins[x].op)) return true;
    if (blockOf[x] != h && dominates(blockOf[x], from)) return true;
    if (depth > 5) return false;
    switch (ins[x].op)
    {
        case Op.add: case Op.sub: case Op.shl: case Op.mul: return canMake(ins[x].a, h, from, depth + 1) && canMake(ins[x].b, h, from, depth + 1);
        case Op.zext: case Op.sext: return canMake(ins[x].a, h, from, depth + 1);
        default: return false;
    }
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
                    foreach (q; next[0 .. n]) if (!overlap(l.base, l.off, sz, q.base, q.off, q.size)) next[m++] = q;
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
