/**
 * Kernel backend: straight line code to vectors.
 *
 * Four stores of floats next to each other (or two of doubles), like the elements of a vector or of a row
 * of a matrix, become one of 128 bits where what they store is computed in the same way from values
 * that are next to each other in memory too, or equal.
 *
 * Copyright: Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:   $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 */
module dmd.backend.kern.slp;

import dmd.backend.kern.ssa;

nothrow:

private enum Kind : ubyte { op, load, store, splat }

/// What becomes one instruction: a scalar one in each lane
private struct Node
{
    Kind kind; ubyte ty;
    bool dead;                  // cannot become one, or is needed by none that does
    uint[4] lane;
    uint[2] kid = [none, none];
    uint home, at;              // the block it is in, and the last of its lanes, where the instruction for all of them goes
    bool hoisted;               // on the hoist list of that block
    uint refs;                  // uses of (each lane of) it by other nodes
}

private __gshared
{
    Node[96] nodes;
    uint nnodes, nl;            // nl: lanes
    uint blk;                   // the block being looked at
    Vec!uint groupStores;       // the scalar stores of the block
}

/// Turns groups of stores into vector stores. Returns whether there was one; then call dce() again.
bool slpStores()
{
    import core.stdc.stdlib : getenv;
    __gshared int off = -1;
    if (off < 0) off = getenv("DMD_KERN_NOSLP") !is null;
    if (off) return false;
    bool any = false;
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        if (B[b].memEpoch < 2) continue;
        groupStores.n = 0;
        foreach (v; B[b].first .. B[b].last)
        {
            const i = &ins[v];
            if (i.op == Op.store && i.ty >= Ty.i32 && !isVec(i.ty) && i.ty != Ty.none && blockOf[v] == b && !(i.fl & (Fvolatile | Fhoisted)))
                groupStores.push(v);
        }
        if (groupStores.n < 2 || groupStores.n > 256) continue;
        blk = b;
        if (trySlp()) any = true;
    }
    return any;
}

private uint laneSize(ubyte ty) { return ty == Ty.i64 || ty == Ty.f64 ? 8 : 4; }

private bool trySlp()
{
    bool any = false;
    static immutable ubyte[4] types = [Ty.f32, Ty.f64, Ty.i32, Ty.i64];
    foreach (ty; types)
    {
        nnodes = 0;
        nl = 16 / laneSize(ty);
        uint ngroups = 0;
        foreach (k, s; groupStores[])
        {
            auto i = &ins[s];
            if (i.op != Op.store || i.ty != ty) continue;
            const base = resolve(i.a);
            // the lowest of a group: nothing is stored right before it, or what is belongs to a group already
            uint[4] lane = none;
            lane[0] = s;
            bool low = true;
            foreach (t; groupStores[])
            {
                auto j = &ins[t];
                if (t == s || j.op != Op.store || j.ty != ty || resolve(j.a) != base) continue;
                const d = cast(long)cast(int)j.c - cast(int)i.c;
                if (d == 0 || (d < 0 && d > -16 && d % laneSize(ty))) { low = false; break; }
                if (d == -cast(long)laneSize(ty) && !grouped(t)) { low = false; break; }
                if (d > 0 && d < 16 && d % laneSize(ty) == 0) lane[cast(uint)d / laneSize(ty)] = t;
            }
            if (!low) continue;
            bool full = true;
            foreach (t; lane[0 .. nl]) if (t == none || grouped(t)) full = false;
            if (!full || nnodes == nodes.length) continue;
            const n = nnodes++;
            nodes[n] = Node(Kind.store, ty);
            nodes[n].lane = lane;
            place(nodes[n]);
            uint[4] val = none;
            foreach (m; 0 .. nl) val[m] = resolve(ins[lane[m]].b);
            const kid = build(val, ty);
            if (kid == none) { nodes[n].dead = true; continue; }
            nodes[n].kid[0] = kid;
            ngroups++;
        }
        if (ngroups && settle() && emitNodes()) any = true;
    }
    return any;
}

/// Is the store t in a group already?
private bool grouped(uint t)
{
    foreach (ref n; nodes[0 .. nnodes])
        if (n.kind == Kind.store && !n.dead)
            foreach (x; n.lane[0 .. nl]) if (x == t) return true;
    return false;
}

/// The node for these values, or none
private uint build(ref uint[4] lane, ubyte ty, int depth = 0)
{
    bool same = true, consts = true;
    foreach (v; lane[0 .. nl])
    {
        if (v != lane[0]) same = false;
        if (!isConst(v)) consts = false;
    }
    if (consts && !same)
    {
        same = true;
        foreach (v; lane[0 .. nl]) if (constVal(v) != constVal(lane[0]) || ins[v].ty != ins[lane[0]].ty) same = false;
    }
    if (same)
    {
        foreach (n; 0 .. nnodes) if (nodes[n].kind == Kind.splat && nodes[n].lane[0] == lane[0]) return n;
        if (nnodes == nodes.length || (!isConst(lane[0]) && ins[lane[0]].ty != ty) || (isVirtual(ins[lane[0]].op) && !isConst(lane[0]))) return none;
        nodes[nnodes] = Node(Kind.splat, ty);
        nodes[nnodes].lane = lane;
        return nnodes++;
    }
    if (depth > 24) return none;
    const i0 = &ins[lane[0]];
    foreach (k, v; lane[0 .. nl])
    {
        const i = &ins[v];
        if (i.op != i0.op || i.ty != ty || isConst(v) || blockOf[v] != blockOf[lane[0]] || ((i.fl ^ i0.fl) & Fhoisted) || (i.fl & Fvolatile) || !(i.fl & Flive)) return none;
        foreach (w; lane[0 .. k]) if (v == w) return none;
    }
    foreach (n; 0 .. nnodes) if (nodes[n].kind != Kind.splat && nodes[n].kind != Kind.store && nodes[n].lane[0 .. nl] == lane[0 .. nl]) return n;
    if (i0.op == Op.load)
    {
        foreach (k, v; lane[0 .. nl])
            if (resolve(ins[v].a) != resolve(i0.a) || cast(int)ins[v].c - cast(long)cast(int)i0.c != k * laneSize(ty)) return none;
        if (nnodes == nodes.length) return none;
        nodes[nnodes] = Node(Kind.load, ty);
        nodes[nnodes].lane = lane;
        place(nodes[nnodes]);
        return nnodes++;
    }
    bool two = true, commut = false;
    switch (i0.op)
    {
        case Op.fadd: case Op.fmul: commut = true; break;
        case Op.fsub: case Op.fdiv: break;
        case Op.fneg: case Op.fabs: case Op.fsqrt: two = false; break;
        case Op.add: case Op.and: case Op.or: case Op.xor: commut = true; break;
        case Op.sub: break;
        default: return none;
    }
    uint[4] a = none, b = none;
    foreach (k, v; lane[0 .. nl])
    {
        a[k] = resolve(ins[v].a);
        if (!two) continue;
        b[k] = resolve(ins[v].b);
        if (commut && k && alike(a[0], b[k], k, ty) + alike(b[0], a[k], k, ty) > alike(a[0], a[k], k, ty) + alike(b[0], b[k], k, ty))
        {
            const t = a[k]; a[k] = b[k]; b[k] = t;
        }
    }
    uint[2] kid = [build(a, ty, depth + 1), none];
    if (kid[0] == none) return none;
    if (two && (kid[1] = build(b, ty, depth + 1)) == none) return none;
    if (nnodes == nodes.length) return none;
    nodes[nnodes] = Node(Kind.op, ty);
    nodes[nnodes].lane = lane;
    place(nodes[nnodes]);
    nodes[nnodes].kid = kid;
    return nnodes++;
}

/// How well does y fit in lane k beside x in the first one?
private int alike(uint x, uint y, size_t k, ubyte ty)
{
    if (x == y) return 3;
    if (isConst(x) || isConst(y) || ins[x].op != ins[y].op) return 0;
    if (ins[x].op != Op.load) return 1;
    return resolve(ins[x].a) != resolve(ins[y].a) ? 1 : cast(int)ins[y].c - cast(long)cast(int)ins[x].c == k * laneSize(ty) ? 4 : 2;
}

/// Finds where the instruction for all lanes goes
private void place(ref Node n)
{
    n.home = blockOf[n.lane[0]];
    n.hoisted = (ins[n.lane[0]].fl & Fhoisted) != 0;
    n.at = n.lane[0];
    if (n.hoisted)
    {
        for (uint h = B[n.home].hoistHead; h != none; h = hoistNext[h]) foreach (v; n.lane[0 .. nl]) if (v == h) n.at = h;
    }
    else foreach (v; n.lane[1 .. nl]) if (v > n.at) n.at = v;
}

/// Leave the nodes that can become one instruction, and count what that saves. Returns whether it is worth it
private bool settle()
{
    foreach (ref n; nodes[0 .. nnodes])
        if (!n.dead && (n.kind == Kind.store || n.kind == Kind.load) && !movable(n)) n.dead = true;
    while (true)
    {
        // what is needed by the stores that are left
        foreach (ref n; nodes[0 .. nnodes]) n.refs = 0;
        bool changed = false;
        void walk(uint x)
        {
            auto n = &nodes[x];
            if (n.refs++) return;
            foreach (k; n.kid) if (k != none) walk(k);
        }
        foreach (ref n; nodes[0 .. nnodes]) if (n.kind == Kind.store && !n.dead) walk(n.kid[0]);
        // each lane is used by nothing else, and its operands become one instruction
        foreach (ref n; nodes[0 .. nnodes])
        {
            if (n.dead || (n.kind != Kind.store && !n.refs)) continue;
            if (n.kind == Kind.op || n.kind == Kind.load)
                foreach (v; n.lane[0 .. nl]) if (uses[v] != n.refs) n.dead = true;
            foreach (k; n.kid) if (k != none && nodes[k].dead) n.dead = true;
            // (two lanes have room for one value to be put in both)
            if (nl == 2 && n.kid[1] != none && n.kid[0] != n.kid[1] && nodes[n.kid[0]].kind == Kind.splat && nodes[n.kid[1]].kind == Kind.splat) n.dead = true;
            if (n.dead) changed = true;
        }
        if (!changed) break;
    }
    int gain = 0;
    foreach (ref n; nodes[0 .. nnodes])
    {
        if (n.dead || (n.kind != Kind.store && !n.refs)) continue;
        final switch (n.kind)
        {
            case Kind.op: case Kind.store: gain += nl - 1; break;
            case Kind.load: gain += nl == 4 ? 1 : 0; break;
            case Kind.splat: gain -= isConst(n.lane[0]) && constVal(n.lane[0]) == 0 ? 1 : 2; break;
        }
    }
    return gain >= 2;
}

/// Can the loads or stores all be made where the last of them is?
private bool movable(ref const Node n)
{
    if (n.hoisted) return n.kind == Kind.load;          // (nothing there writes memory)
    const last = n.at;
    uint first = last;
    foreach (v; n.lane[0 .. nl]) if (v < first) first = v;
    const isLoad = n.kind == Kind.load;
    const sz = laneSize(n.ty);
    foreach (x; first + 1 .. last)
    {
        const i = &ins[x];
        if (blockOf[x] != n.home || (i.fl & Fhoisted)) continue;
        switch (i.op)
        {
            case Op.call: case Op.callhi: case Op.memcpy: case Op.tlsaddr: case Op.trap: return false;
            case Op.load: if (isLoad) continue; break;
            case Op.store: break;
            default: continue;
        }
        if (i.fl & Fvolatile) return false;
        const xs = isVec(i.ty) ? 16 : tyBytes(i.ty);
        foreach (v; n.lane[0 .. nl])
            if (v < x && overlap(resolve(ins[v].a), cast(int)ins[v].c, sz, resolve(i.a), cast(int)i.c, xs)) return false;
    }
    return true;
}

private bool emitNodes()
{
    import core.stdc.stdlib : getenv;
    __gshared int log = -1;
    if (log < 0) log = getenv("DMD_KERN_VECLOG") !is null;
    const ubyte vty = nl == 4 ? Ty.v4 : Ty.v2;
    uint made = 0;
    static struct Splat { uint val, at, home; }
    Splat[64] splats = void;
    uint nsplats = 0;
    foreach (x; 0 .. nnodes)
    {
        auto n = &nodes[x];
        if (n.dead || n.kind == Kind.splat || (n.kind != Kind.store && !n.refs)) continue;
        const at = n.at;
        uint[4] spare = none;
        uint nspare = 0;
        const ushort keep = cast(ushort)(Flive | (n.hoisted ? Fhoisted : 0));
        foreach (v; n.lane[0 .. nl]) if (v != at) spare[nspare++] = v;
        /// what the operand is now; a value in all lanes takes the place of one of the scalar instructions
        uint operand(uint k)
        {
            auto o = &nodes[k];
            if (o.kind != Kind.splat) return o.at;
            const s = o.lane[0];
            foreach (ref q; splats[0 .. nsplats]) if (!n.hoisted && q.home == n.home && q.at < at && (q.val == s || (isConst(s) && isConst(q.val) && constVal(s) == constVal(q.val)))) return q.at;
            if (!nspare) return none;
            const t = spare[--nspare];
            ins[t] = Ins(Op.vdup, vty, keep, s, 0, 0);
            if (!n.hoisted && nsplats < splats.length) splats[nsplats++] = Splat(s, t, n.home);
            return t;
        }
        const first = ins[n.lane[0]];
        const op = first.op;
        uint a = none, b = none;
        if (n.kind == Kind.store) b = operand(n.kid[0]);
        else if (n.kind == Kind.op)
        {
            a = operand(n.kid[0]);
            b = n.kid[1] == none ? 0 : n.kid[1] == n.kid[0] ? a : operand(n.kid[1]);
        }
        assert(n.kind == Kind.load || (b != none && (n.kind != Kind.op || a != none)));
        foreach (v; spare[0 .. nspare]) ins[v] = Ins(Op.nop, Ty.none, n.hoisted ? Fhoisted : 0, 0, 0, 0);
        final switch (n.kind)
        {
            case Kind.store: ins[at] = Ins(Op.store, vty, Flive | Fpinned, resolve(first.a), b, first.c); B[blk].memEpoch -= nl - 1; made++; break;
            case Kind.load: ins[at] = Ins(Op.load, vty, keep | Fpinned, resolve(first.a), ins[at].b, first.c); break;
            case Kind.op: ins[at] = Ins(op, vty, keep, a, b, 0); break;
            case Kind.splat: assert(0);
        }
    }
    if (log && made)
    {
        import core.stdc.stdio : fprintf, stderr;
        import dmd.backend.cc : funcsym_p;
        fprintf(stderr, "KERN slp: %u stores of %u lanes in B%u of %s\n", made, nl, blk, funcsym_p.Sident.ptr);
    }
    return made != 0;
}
