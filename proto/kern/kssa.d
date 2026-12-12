/// Backend kernel prototype, part 1: flat SSA IR, construction from expression trees, and the mid-end passes.
///
/// One function at a time; every array is reused across functions (no allocation in steady state).
module kssa;
import kir;
import core.stdc.string : memset;

enum Op : ubyte
{
    nop, copy,          // copy: a = forwarded-to value (used to replace values without use lists)
    konst,              // a,b = low/high 32 bits
    param,              // c = incoming slot
    phi,                // a = first operand index in phiops, b = count, c = variable (while incomplete)
    frameaddr,          // c = local symbol, a = offset
    globaddr,           // c = global id, a = offset
    // pure integer
    add, sub, mul, and, or, xor, shl, shr, sar, rol, neg, not_,
    sext, zext,         // c = source bits
    cmp,                // c = Cond; ty = operand type
    select,             // a = cond, b = index into args (true, false)
    // pure but trapping (never hoisted)
    sdiv, udiv, smod, umod,
    // float (pure)
    fadd, fsub, fmul, fdiv, fneg, fcmp, cvt, funary,
    // pinned
    load,               // a = address, c = offset
    store,              // a = address, b = value, c = offset
    call,               // a = first arg in args, b = count, c = callee (global id, or ~0 for indirect: args[a] is the target)
    callhi,             // a = call
    memcpy,             // a = dst, b = src, c = size
    opaque,             // a = first arg in args, b = count, c = raw operator
}

enum Cond : ubyte { eq, ne, lt, le, gt, ge, ult, ule, ugt, uge }
Cond condNot(Cond c) { static immutable Cond[10] t = [Cond.ne, Cond.eq, Cond.ge, Cond.gt, Cond.le, Cond.lt, Cond.uge, Cond.ugt, Cond.ule, Cond.ult]; return t[c]; }
Cond condSwap(Cond c) { static immutable Cond[10] t = [Cond.eq, Cond.ne, Cond.gt, Cond.ge, Cond.lt, Cond.le, Cond.ugt, Cond.uge, Cond.ult, Cond.ule]; return t[c]; }

enum Ty : ubyte { i8, i16, i32, i64, f32 = 6, f64 = 7, none = 15 }
bool isFloat(ubyte t) { return (t & 4) != 0 && t != Ty.none; }

enum : ushort { Flive = 1, Fhoisted = 2, Ffused = 4, Fpinned = 8, Fnospill = 16 }

struct Ins { Op op; ubyte ty; ushort fl; uint a, b, c; }   // 16 bytes

enum Term : ubyte { none, jmp, br, ret, retv, sw, exit }

struct Blk
{
    uint first, last;       // instructions [first, last) created while this block was current
    uint phiHead;           // phis, linked through phiNext
    uint predHead;          // predecessor edges, linked through edges[].next
    uint npred;
    uint hoistHead, hoistTail;  // instructions hoisted into this block, linked through hoistNext
    Term term; bool sealed; bool reach;
    uint cond;              // br: condition; retv: value; sw: value
    uint s0, s1;            // successors; sw: s0 = first index in swsucc, s1 = count
    uint retHi;
    uint rpo, idom, loop;   // loop: innermost loop header (block id) or ~0
    uint memEpoch;
}
struct Edge { uint from, next; }

enum uint none = uint.max;

/// Growable array without bounds checks in release and without reallocation in steady state
struct Vec(T)
{
    T* p; uint n, cap;
    ref T opIndex(size_t i) { pragma(inline, true); return p[i]; }
    uint push(T v) { pragma(inline, true); if (n == cap) grow(n + 1); p[n] = v; return n++; }
    void grow(uint need) { import core.stdc.stdlib : realloc; cap = cap ? cap * 2 : 1024; while (cap < need) cap *= 2; p = cast(T*)realloc(p, cap * T.sizeof); }
    void setLen(uint len) { if (len > cap) grow(len); n = len; }
    T[] opSlice() { return p[0 .. n]; }
}

__gshared
{
    Vec!Ins ins;
    Vec!uint blockOf;        // per instruction
    Vec!uint phiNext;        // per instruction (phis)
    Vec!uint hoistNext;      // per instruction
    Vec!Blk B;
    Vec!Edge edges;
    Vec!uint phiops;
    Vec!uint args;
    Vec!uint swsucc; Vec!long swval;
    Vec!uint curdef;         // [block * nvar + var]
    Vec!ubyte varTy;         // per variable
    Vec!ubyte symState;      // per local symbol: 0 memory, 1 promoted scalar, 2 promoted pair
    uint nvar, cur, entry;
    // hash table for value numbering
    uint[] htab; uint[] hstamp; uint hgen;
    // statistics
    ulong statNodes, statIns, statPhis, statFolded, statCse, statGvn, statHoisted, statDead, statLoadFwd, statSkipped, statUnsupported;
    bool funcUnsupported;    // uses something the kernel only approximates (not eligible for execution checks)
    Func* F;
}

enum HBITS = 16;

shared static this() { htab = new uint[1 << HBITS]; hstamp = new uint[1 << HBITS]; }

// ---------------------------------------------------------------- instruction creation

uint resolve(uint v) { pragma(inline, true); while (v != none && ins[v].op == Op.copy) v = ins[v].a; return v; }

uint emitRaw(Op op, ubyte ty, uint a, uint b, uint c, ushort fl = 0)
{
    pragma(inline, true);
    const v = ins.push(Ins(op, ty, fl, a, b, c));
    blockOf.push(cur);
    return v;
}

uint hashKey(Op op, ubyte ty, uint a, uint b, uint c)
{
    pragma(inline, true);
    ulong h = (cast(ulong)a * 0x9E3779B97F4A7C15UL) ^ (cast(ulong)b * 0xC2B2AE3D27D4EB4FUL) ^ (cast(ulong)c * 0x165667B19E3779F9UL) ^ (op | (ty << 8));
    h ^= h >> 29; h *= 0xBF58476D1CE4E5B9UL;
    return cast(uint)(h >> (64 - HBITS));
}

/// Find or create a pure instruction. During construction `local` restricts reuse to the current block
/// (global reuse is decided by the GVN pass, which knows the dominator tree).
uint pure_(Op op, ubyte ty, uint a, uint b, uint c)
{
    uint h = hashKey(op, ty, a, b, c);
    for (;; h = (h + 1) & ((1 << HBITS) - 1))
    {
        if (hstamp[h] != hgen) break;
        const w = htab[h];
        const i = &ins[w];
        if (i.op == op && i.ty == ty && i.a == a && i.b == b && i.c == c)
        {
            if (blockOf[w] == cur || op == Op.konst || op == Op.frameaddr || op == Op.globaddr) { statCse++; return w; }
            htab[h] = emitRaw(op, ty, a, b, c);     // a later definition replaces the entry
            return htab[h];
        }
    }
    const v = emitRaw(op, ty, a, b, c);
    hstamp[h] = hgen; htab[h] = v;
    return v;
}

uint konst(ubyte ty, ulong val)
{
    if (ty == Ty.i32) val &= 0xFFFF_FFFF; else if (ty == Ty.i16) val &= 0xFFFF; else if (ty == Ty.i8) val &= 0xFF;
    return pure_(Op.konst, ty, cast(uint)val, cast(uint)(val >> 32), 0);
}
bool isConst(uint v) { pragma(inline, true); return ins[v].op == Op.konst; }
ulong constVal(uint v) { pragma(inline, true); return ins[v].a | (cast(ulong)ins[v].b << 32); }
long sconstVal(uint v)
{
    const u = constVal(v);
    final switch (cast(Ty)(ins[v].ty & 3)) { case Ty.i8: return cast(byte)u; case Ty.i16: return cast(short)u; case Ty.i32: return cast(int)u; case Ty.i64: return cast(long)u;
        case Ty.f32: case Ty.f64: case Ty.none: return 0; }
}

/// Binary integer operation with folding and algebraic simplification
uint binop(Op op, ubyte ty, uint a, uint b)
{
    if (isConst(a) && isConst(b))
    {
        const x = constVal(a), y = constVal(b); const sx = sconstVal(a), sy = sconstVal(b);
        const bits = 8u << (ty & 3);
        ulong r; bool ok = true;
        switch (op)
        {
            case Op.add: r = x + y; break;
            case Op.sub: r = x - y; break;
            case Op.mul: r = x * y; break;
            case Op.and: r = x & y; break;
            case Op.or: r = x | y; break;
            case Op.xor: r = x ^ y; break;
            case Op.shl: r = y < bits ? x << y : 0; break;
            case Op.shr: r = y < bits ? x >> y : 0; break;
            case Op.sar: r = cast(ulong)(sx >> (y < bits ? y : bits - 1)); break;
            case Op.sdiv: if (sy == 0 || (sy == -1 && sx == long.min)) ok = false; else r = cast(ulong)(sx / sy); break;
            case Op.udiv: if (y == 0) ok = false; else r = x / y; break;
            case Op.smod: if (sy == 0 || sy == -1) ok = false; else r = cast(ulong)(sx % sy); break;
            case Op.umod: if (y == 0) ok = false; else r = x % y; break;
            default: ok = false;
        }
        if (ok) { statFolded++; return konst(ty, r); }
    }
    if ((op == Op.or || op == Op.xor || op == Op.add) && ty >= Ty.i32 && !isConst(a) && !isConst(b))
    {   // (x << c) | (x >> (bits - c)) => rol(x, c)
        auto p = &ins[a], q = &ins[b];
        if (p.op == Op.shr && q.op == Op.shl) { auto t = p; p = q; q = t; }
        if (p.op == Op.shl && q.op == Op.shr && p.a == q.a && p.ty == ty && q.ty == ty && isConst(p.b) && isConst(q.b)
            && constVal(p.b) + constVal(q.b) == (ty == Ty.i64 ? 64 : 32) && constVal(p.b) != 0 && constVal(q.b) != 0)
        { statFolded++; return pure_(Op.rol, ty, p.a, p.b, 0); }
    }
    const commut = op == Op.add || op == Op.mul || op == Op.and || op == Op.or || op == Op.xor;
    if (commut && (isConst(a) || (!isConst(b) && a > b))) { const t = a; a = b; b = t; }   // canonical order: constant last
    if (isConst(b))
    {
        const y = constVal(b);
        switch (op)
        {
            case Op.add: case Op.sub: case Op.or: case Op.xor: case Op.shl: case Op.shr: case Op.sar:
                if (y == 0) { statFolded++; return a; }
                break;
            case Op.mul:
                if (y == 1) { statFolded++; return a; }
                if (y == 0) { statFolded++; return b; }
                if ((y & (y - 1)) == 0) { import core.bitop : bsf; statFolded++; return binop(Op.shl, ty, a, konst(ty, bsf(y))); }
                break;
            case Op.udiv:
                if (y == 1) { statFolded++; return a; }
                if (y && (y & (y - 1)) == 0) { import core.bitop : bsf; statFolded++; return binop(Op.shr, ty, a, konst(ty, bsf(y))); }
                break;
            case Op.and:
                if (y == 0) { statFolded++; return b; }
                if (y == (ty == Ty.i64 ? ulong.max : (1UL << (8 << (ty & 3))) - 1)) { statFolded++; return a; }
                break;
            default: break;
        }
        // (x + c1) + c2 => x + (c1 + c2)
        if ((op == Op.add || op == Op.sub) && ins[a].op == Op.add && isConst(ins[a].b) && ins[a].ty == ty)
        {
            statFolded++;
            const c1 = constVal(ins[a].b);
            return binop(Op.add, ty, ins[a].a, konst(ty, op == Op.add ? c1 + y : c1 - y));
        }
        if (op == Op.sub) return binop(Op.add, ty, a, konst(ty, 0 - y));   // canonicalise x - c => x + (-c)
    }
    if (a == b)
    {
        if (op == Op.sub || op == Op.xor) { statFolded++; return konst(ty, 0); }
        if (op == Op.and || op == Op.or) { statFolded++; return a; }
    }
    return pure_(op, ty, a, b, 0);
}

uint cmpop(Cond c, ubyte ty, uint a, uint b)
{
    if (isConst(a) && isConst(b))
    {
        const x = constVal(a), y = constVal(b); const sx = sconstVal(a), sy = sconstVal(b);
        bool r;
        final switch (c)
        {
            case Cond.eq: r = x == y; break; case Cond.ne: r = x != y; break;
            case Cond.lt: r = sx < sy; break; case Cond.le: r = sx <= sy; break; case Cond.gt: r = sx > sy; break; case Cond.ge: r = sx >= sy; break;
            case Cond.ult: r = x < y; break; case Cond.ule: r = x <= y; break; case Cond.ugt: r = x > y; break; case Cond.uge: r = x >= y; break;
        }
        statFolded++;
        return konst(Ty.i32, r);
    }
    if (isConst(a)) { const t = a; a = b; b = t; c = condSwap(c); }
    if (a == b) { statFolded++; return konst(Ty.i32, c == Cond.eq || c == Cond.le || c == Cond.ge || c == Cond.ule || c == Cond.uge); }
    // (cmp x) != 0 => cmp x ; (cmp x) == 0 => !cmp x
    if (isConst(b) && constVal(b) == 0 && ins[a].op == Op.cmp && (c == Cond.ne || c == Cond.eq))
    {
        statFolded++;
        if (c == Cond.ne) return a;
        return pure_(Op.cmp, ins[a].ty, ins[a].a, ins[a].b, condNot(cast(Cond)ins[a].c));
    }
    return pure_(Op.cmp, ty, a, b, c);
}

uint ext(Op op, ubyte ty, uint a, uint fromBits)
{
    if (isConst(a))
    {
        ulong x = constVal(a);
        if (fromBits < 64) { x &= (1UL << fromBits) - 1; if (op == Op.sext && (x >> (fromBits - 1)) & 1) x |= ~((1UL << fromBits) - 1); }
        statFolded++;
        return konst(ty, x);
    }
    {
        auto j = &ins[a];
        // an extension of an extension from no more bits: extend the original value once
        if (j.c <= fromBits && (j.op == Op.zext || (j.op == Op.sext && op == Op.sext)))
        { statFolded++; return pure_(j.op, ty, j.a, 0, j.c); }
        // narrow loads are zero-extended to the full register by the emitter
        if (op == Op.zext && j.op == Op.load && !isFloat(j.ty) && (8u << (j.ty & 3)) == fromBits && fromBits < 64) { statFolded++; return a; }
    }
    return pure_(op, ty, a, 0, fromBits);
}

// ---------------------------------------------------------------- blocks and variables (Braun et al.)

uint newBlock()
{
    Blk b; b.phiHead = none; b.predHead = none; b.hoistHead = none; b.hoistTail = none; b.loop = none; b.idom = none; b.rpo = none;
    const id = B.push(b);
    const need = (id + 1) * nvar;
    if (curdef.cap < need) curdef.grow(need);
    curdef.n = need;
    if (nvar) memset(curdef.p + id * nvar, 0xFF, nvar * 4);
    return id;
}
void startBlock(uint b) { cur = b; B[b].first = B[b].last = ins.n; }
void endBlock() { B[cur].last = ins.n; }
void addEdge(uint from, uint to) { B[to].predHead = edges.push(Edge(from, B[to].predHead)); B[to].npred++; }

void writeVar(uint var, uint blk, uint v) { pragma(inline, true); curdef[blk * nvar + var] = v; }

uint newPhi(uint blk, uint var)
{
    const save = cur; cur = blk;
    const v = emitRaw(Op.phi, varTy[var], 0, 0, var);
    cur = save;
    phiNext.setLen(ins.n);
    phiNext[v] = B[blk].phiHead; B[blk].phiHead = v;
    statPhis++;
    return v;
}

uint readVar(uint var, uint blk)
{
    const v = curdef[blk * nvar + var];
    if (v != none) return resolve(v);
    return readVarRec(var, blk);
}

uint readVarRec(uint var, uint blk)
{
    uint val;
    if (!B[blk].sealed)
        val = newPhi(blk, var);                         // incomplete: operands are added when the block is sealed
    else if (B[blk].npred == 1)
        val = readVar(var, edges[B[blk].predHead].from);
    else if (B[blk].npred == 0)
        val = konst(varTy[var], 0);                     // read of an uninitialised variable
    else
    {
        const phi = newPhi(blk, var);
        writeVar(var, blk, phi);
        val = addPhiOperands(var, phi);
    }
    writeVar(var, blk, val);
    return val;
}

uint addPhiOperands(uint var, uint phi)
{
    const blk = blockOf[phi];
    const first = phiops.n;
    phiops.setLen(first + B[blk].npred);
    uint k = 0;
    for (uint e = B[blk].predHead; e != none; e = edges[e].next)
    {
        const v = readVar(var, edges[e].from);          // may grow phiops
        phiops[first + k++] = v;
    }
    ins[phi].a = first; ins[phi].b = k;
    return tryRemoveTrivialPhi(phi);
}

uint tryRemoveTrivialPhi(uint phi)
{
    uint same = none;
    foreach (i; 0 .. ins[phi].b)
    {
        const op = resolve(phiops[ins[phi].a + i]);
        if (op == same || op == phi) continue;
        if (same != none) return phi;
        same = op;
    }
    if (same == none) same = konst(ins[phi].ty, 0);
    ins[phi].op = Op.copy; ins[phi].a = same;           // users see `same` through resolve()
    statPhis--;
    return same;
}

void sealBlock(uint blk)
{
    B[blk].sealed = true;
    for (uint p = B[blk].phiHead; p != none; p = phiNext[p])
        if (ins[p].op == Op.phi && ins[p].b == 0)
            addPhiOperands(ins[p].c, p);
}

// ---------------------------------------------------------------- lowering of expression trees

struct V { uint lo = none, hi = none; }

ubyte tyOf(ref const Node n)
{
    pragma(inline, true);
    if (n.fl & 1) return n.sz == 4 ? Ty.f32 : Ty.f64;
    switch (n.sz) { case 1: return Ty.i8; case 2: return Ty.i16; case 4: return Ty.i32; case 0: return Ty.none; default: return Ty.i64; }
}
ubyte ityOfSize(uint sz) { switch (sz) { case 1: return Ty.i8; case 2: return Ty.i16; case 4: return Ty.i32; default: return Ty.i64; } }

__gshared uint[] inblk;         // SSA block of each input block
__gshared uint[] predsLeft;     // input predecessors not yet lowered

/// Decide which locals become SSA variables: scalars (and 16-byte pairs) whose address is never taken
/// and that are only read and written whole. A real front end knows this; here it is one linear scan.
void classifySymbols()
{
    const ns = F.nsym;
    symState.setLen(ns);
    foreach (i; 0 .. ns)
    {
        const s = &syms[F.sym0 + i];
        const cls = s.sclass;
        const local = cls == 1 || cls == 4 || cls == 8 || cls == 9 || cls == 10 || cls == 11;
        if (!local || (s.fl & (4 | 16))) symState[i] = 0;
        else if (s.size == 16 && !(s.fl & 1)) symState[i] = 2;
        else if (s.size <= 8 && s.size) symState[i] = 1;
        else symState[i] = 0;
    }
    auto nd = nodes.ptr + F.node0;
    foreach (k; 0 .. F.nnode)
    {
        const n = nd + k;
        if (n.op == E.relconst) { if (n.sym >= 0 && !(k && n[-1].op == E.ind)) symState[n.sym] = 0; }
        else if ((n.op == E.var || (n.op == E.ind && n[1].op == E.relconst)) && n[n.op == E.ind].sym >= 0 && symState[n[n.op == E.ind].sym])
        {
            const sym = n[n.op == E.ind].sym; const off = n[n.op == E.ind].off;
            const s = &syms[F.sym0 + sym];
            if (symState[sym] == 1) { if (off != 0 || n.sz != s.size || ((n.fl ^ s.fl) & 1)) symState[sym] = 0; }
            else if (!((off == 0 && (n.sz == 16 || n.sz == 8)) || (off == 8 && n.sz == 8)) || (n.fl & 1)) symState[sym] = 0;
        }
        else if (n.op == E.addr && n[1].op == E.var && n[1].sym >= 0) symState[n[1].sym] = 0;
        else if ((n.op == E.streq || n.op == E.strpar) ) { /* operands are lvalues taken by address: handled by lvalue lowering */
            if (n[1].op == E.var && n[1].sym >= 0) symState[n[1].sym] = 0;
            if (n.e2 >= 0 && nodes[n.e2].op == E.var && nodes[n.e2].sym >= 0) symState[nodes[n.e2].sym] = 0; }
    }
    varTy.setLen(ns * 2);
    foreach (i; 0 .. ns)
    {
        const s = &syms[F.sym0 + i];
        varTy[2 * i] = symState[i] == 2 ? Ty.i64 : (s.fl & 1) ? (s.size == 4 ? Ty.f32 : Ty.f64) : ityOfSize(s.size);
        varTy[2 * i + 1] = Ty.i64;
    }
    nvar = ns * 2;
}

uint symAddr(int sym, long off)
{
    if (sym >= 0) return pure_(Op.frameaddr, Ty.i64, cast(uint)off, 0, sym);
    return pure_(Op.globaddr, Ty.i64, cast(uint)off, 0, -sym - 1);
}

struct Addr { uint base; int off; }
Addr splitAddr(uint a)
{
    const i = &ins[a];
    if (i.op == Op.add && isConst(i.b)) { const c = sconstVal(i.b); if (c == cast(int)c) return Addr(i.a, cast(int)c); }
    if (i.op == Op.frameaddr || i.op == Op.globaddr) return Addr(a, 0);
    return Addr(a, 0);
}

// Loads within a block are value numbered against the block's memory epoch; a store forwards its value.
struct LastStore { uint base; int off; ubyte ty; uint val; uint blk; uint epoch; }
__gshared LastStore lastStore;

uint load(ubyte ty, Addr a)
{
    if (lastStore.blk == cur && lastStore.epoch == B[cur].memEpoch && lastStore.base == a.base && lastStore.off == a.off && lastStore.ty == ty)
    { statLoadFwd++; return lastStore.val; }
    // value number (load, base, off, epoch) within the block
    uint h = hashKey(Op.load, ty, a.base, B[cur].memEpoch + cur * 7919, cast(uint)a.off);
    for (;; h = (h + 1) & ((1 << HBITS) - 1))
    {
        if (hstamp[h] != hgen) break;
        const w = htab[h];
        const i = &ins[w];
        if (i.op == Op.load && i.ty == ty && i.a == a.base && i.c == cast(uint)a.off && blockOf[w] == cur && i.b == B[cur].memEpoch)
        { statLoadFwd++; return w; }
    }
    const v = emitRaw(Op.load, ty, a.base, B[cur].memEpoch, cast(uint)a.off, Fpinned);
    hstamp[h] = hgen; htab[h] = v;
    return v;
}
void store(ubyte ty, Addr a, uint val)
{
    emitRaw(Op.store, ty, a.base, val, cast(uint)a.off, Fpinned);
    B[cur].memEpoch++;
    lastStore = LastStore(a.base, a.off, ty, val, cur, B[cur].memEpoch);
}
void clobberMemory() { B[cur].memEpoch++; }

/// Address of an lvalue tree (var or ind)
Addr lvalueAddr(uint n)
{
    const nd = &nodes[n];
    if (nd.op == E.var) return Addr(symAddr(nd.sym, 0), cast(int)nd.off);
    if (nd.op == E.ind) return splitAddr(lower(n + 1).lo);
    if (nd.op == E.comma) { lower(n + 1); return lvalueAddr(nd.e2); }
    // a value-producing tree used as an lvalue (struct temporaries, calls returning structs): its value is its address
    funcUnsupported = funcUnsupported || !(nd.op == E.call || nd.op == E.ucall || nd.op == E.cond);
    const v = lower(n);
    return Addr(v.lo == none ? konst(Ty.i64, 0) : v.lo, 0);
}

/// Is the lvalue tree n an SSA variable (a promoted local, directly or as *(&local))? Gives the variable number of its low part.
bool lvalueVar(uint n, out uint var)
{
    const nd = &nodes[n];
    const t = nd.op == E.var ? nd : (nd.op == E.ind && nd[1].op == E.relconst) ? nd + 1 : null;
    if (!t || t.sym < 0 || !symState[t.sym]) return false;
    var = 2 * t.sym + (t.off == 8);
    return true;
}

V readLvalue(uint n, out Addr addr, out bool isVar)
{
    const nd = &nodes[n];
    V r;
    uint var;
    if (lvalueVar(n, var))
    {
        isVar = true;
        r.lo = readVar(var, cur);
        if (nd.sz == 16) r.hi = readVar(var + 1, cur);
        return r;
    }
    addr = lvalueAddr(n);
    if (nd.sz == 16 && !(nd.fl & 1)) { r.lo = load(Ty.i64, addr); r.hi = load(Ty.i64, Addr(addr.base, addr.off + 8)); }
    else if (nd.sz > 8 || nd.sz == 0 || (nd.fl & 4)) { funcUnsupported = true; r.lo = load(Ty.i64, addr); }
    else r.lo = load(tyOf(*nd), addr);
    return r;
}

void writeLvalue(uint n, V v, Addr addr, bool isVar)
{
    const nd = &nodes[n];
    uint var;
    if (isVar && lvalueVar(n, var))
    {
        writeVar(var, cur, v.lo);
        if (nd.sz == 16) writeVar(var + 1, cur, v.hi == none ? konst(Ty.i64, 0) : v.hi);
        return;
    }
    if (nd.sz == 16 && !(nd.fl & 1)) { store(Ty.i64, addr, v.lo); store(Ty.i64, Addr(addr.base, addr.off + 8), v.hi == none ? konst(Ty.i64, 0) : v.hi); }
    else store(nd.sz > 8 || nd.sz == 0 ? Ty.i64 : tyOf(*nd), addr, v.lo);
}

uint toBool(V v, ref const Node operand)
{
    uint x = v.lo;
    if (x == none) return konst(Ty.i32, 0);
    if (v.hi != none) x = binop(Op.or, Ty.i64, v.lo, v.hi);
    if (ins[x].op == Op.cmp || ins[x].op == Op.fcmp) return x;
    const ty = v.hi != none ? Ty.i64 : tyOf(operand);
    if (isFloat(ty)) return pure_(Op.fcmp, ty, x, konst(ty, 0), Cond.ne);
    return cmpop(Cond.ne, ty, x, konst(ty, 0));
}

void flattenArgs(uint n, ref uint count)
{
    const nd = &nodes[n];
    if (nd.op == E.param) { flattenArgs(n + 1, count); flattenArgs(nd.e2, count); return; }
    if (nd.op == E.strpar) { const a = lvalueAddr(n + 1); argTmp.push(a.off ? binop(Op.add, Ty.i64, a.base, konst(Ty.i64, a.off)) : a.base); count++; funcUnsupported = true; return; }
    const v = lower(n);
    // pushed hi first: lowerCall reverses the whole list (D ABI passes the last argument in the first register)
    if (v.hi != none) { argTmp.push(v.hi); count++; }
    if (v.lo != none) { argTmp.push(v.lo); count++; }
}
__gshared Vec!uint argTmp;

V lowerCall(uint n)
{
    const nd = &nodes[n];
    const unary = nd.op == E.ucall || nd.op == E.ucallns;
    const base = argTmp.n;
    uint count = 0;
    uint callee = none;
    const fn = &nodes[n + 1];
    if (fn.op == E.var && fn.sym < 0) callee = -fn.sym - 1;
    else
    {
        V t = fn.op == E.ind ? lower(n + 2) : lower(n + 1);
        argTmp.push(t.lo == none ? konst(Ty.i64, 0) : t.lo); count++;
    }
    const fixedArgs = count;
    if (!unary) flattenArgs(nd.e2, count);
    const first = args.n;
    foreach (i; 0 .. fixedArgs) args.push(argTmp[base + i]);
    foreach (i; fixedArgs .. count) args.push(argTmp[base + fixedArgs + count - 1 - i]);
    argTmp.n = base;
    ubyte rty = tyOf(*nd);
    if (nd.sz > 16 || (nd.fl & 4)) { rty = Ty.i64; funcUnsupported = true; }
    V r;
    r.lo = emitRaw(Op.call, rty, first, count, callee, Fpinned);
    if (rty == Ty.none) r.lo = none;
    else if (nd.sz == 16 && !(nd.fl & 1)) { ins[r.lo].ty = Ty.i64; r.hi = emitRaw(Op.callhi, Ty.i64, r.lo, 0, 0, Fpinned); }
    clobberMemory();
    return r;
}

V lowerOpaque(uint n)
{
    const nd = &nodes[n];
    funcUnsupported = true;
    const base = argTmp.n;
    uint count = 0;
    if (arity[nd.rawop] >= 1) flattenArgs(n + 1, count);
    if (arity[nd.rawop] == 2) flattenArgs(nd.e2, count);
    const first = args.n;
    foreach (i; 0 .. count) args.push(argTmp[base + i]);
    argTmp.n = base;
    ubyte rty = tyOf(*nd);
    if (nd.sz > 8) rty = Ty.i64;
    V r;
    r.lo = emitRaw(Op.opaque, rty, first, count, nd.rawop, Fpinned);
    if (nd.sz == 16 && !(nd.fl & 1)) r.hi = emitRaw(Op.callhi, Ty.i64, r.lo, 0, 0, Fpinned);
    if (rty == Ty.none) r.lo = none;
    clobberMemory();
    return r;
}

Op binOpOf(E e, bool uns, bool flt)
{
    switch (e)
    {
        case E.add: case E.addass: case E.postinc: return flt ? Op.fadd : Op.add;
        case E.min: case E.minass: case E.postdec: return flt ? Op.fsub : Op.sub;
        case E.mul: case E.mulass: return flt ? Op.fmul : Op.mul;
        case E.div: case E.divass: return flt ? Op.fdiv : uns ? Op.udiv : Op.sdiv;
        case E.mod: case E.modass: return uns ? Op.umod : Op.smod;
        case E.shl: case E.shlass: return Op.shl;
        case E.shr: case E.shrass: return Op.shr;
        case E.ashr: case E.ashrass: return Op.sar;
        case E.and: case E.andass: return Op.and;
        case E.or: case E.orass: return Op.or;
        case E.xor: case E.xorass: return Op.xor;
        default: assert(0);
    }
}

uint arith(E e, ref const Node nd, uint a, uint b)
{
    const flt = (nd.fl & 1) != 0;
    const ty = tyOf(nd);
    const op = binOpOf(e, (nd.fl & 2) != 0, flt);
    if (flt) { if (e == E.mod || e == E.modass) funcUnsupported = true; return pure_(op, ty, a, b, 0); }
    if (ty < Ty.i32 && (op == Op.shr || op == Op.sar || op == Op.sdiv || op == Op.udiv || op == Op.smod || op == Op.umod))
    {   // narrow operands carry garbage in their upper bits: widen first
        const bits = 8u << ty;
        const sx = op == Op.sar || op == Op.sdiv || op == Op.smod;
        a = ext(sx ? Op.sext : Op.zext, Ty.i32, a, bits);
        if (op != Op.shr && op != Op.sar) b = ext(sx ? Op.sext : Op.zext, Ty.i32, b, bits);
        return binop(op, Ty.i32, a, b);
    }
    return binop(op, ty, a, b);
}

Cond condOf(E e, bool uns)
{
    switch (e)
    {
        case E.eqeq: return Cond.eq; case E.ne: return Cond.ne;
        case E.lt: return uns ? Cond.ult : Cond.lt; case E.le: return uns ? Cond.ule : Cond.le;
        case E.gt: return uns ? Cond.ugt : Cond.gt; case E.ge: return uns ? Cond.uge : Cond.ge;
        default: assert(0);
    }
}

uint lowerCompare(uint n)
{
    const nd = &nodes[n];
    const l = &nodes[n + 1];
    const a = lower(n + 1), b = lower(nd.e2);
    if (a.lo == none || b.lo == none) { funcUnsupported = true; return konst(Ty.i32, 0); }
    if (l.fl & 1) return pure_(Op.fcmp, tyOf(*l), a.lo, b.lo, condOf(nd.op, false));
    if (a.hi != none || b.hi != none)
    {   // 128-bit equality; ordering is rare and only approximated
        if (nd.op != E.eqeq && nd.op != E.ne) funcUnsupported = true;
        const x = binop(Op.or, Ty.i64, binop(Op.xor, Ty.i64, a.lo, b.lo), binop(Op.xor, Ty.i64, a.hi == none ? konst(Ty.i64, 0) : a.hi, b.hi == none ? konst(Ty.i64, 0) : b.hi));
        return cmpop(nd.op == E.eqeq ? Cond.eq : Cond.ne, Ty.i64, x, konst(Ty.i64, 0));
    }
    const uns = (l.fl & 2) != 0 || (nodes[nd.e2].fl & 2) != 0;
    return cmpop(condOf(nd.op, uns), tyOf(*l), a.lo, b.lo);
}

/// Lower a tree as a branch: control continues at t when it is true, at f when false
void lowerBranch(uint n, uint t, uint f)
{
    const nd = &nodes[n];
    switch (nd.op)
    {
        case E.andand: { const mid = newBlock(); lowerBranch(n + 1, mid, f); sealBlock(mid); startBlock(mid); lowerBranch(nd.e2, t, f); return; }
        case E.oror: { const mid = newBlock(); lowerBranch(n + 1, t, mid); sealBlock(mid); startBlock(mid); lowerBranch(nd.e2, t, f); return; }
        case E.not: lowerBranch(n + 1, f, t); return;
        case E.bool_: lowerBranch(n + 1, t, f); return;
        case E.comma: lower(n + 1); lowerBranch(nd.e2, t, f); return;
        default: break;
    }
    uint c;
    if (nd.op >= E.le && nd.op <= E.ne) c = lowerCompare(n);
    else c = toBool(lower(n), *nd);
    endBlock();
    if (isConst(c))
    {
        const dst = constVal(c) ? t : f;
        B[cur].term = Term.jmp; B[cur].s0 = dst; addEdge(cur, dst);
    }
    else
    {
        B[cur].term = Term.br; B[cur].cond = c; B[cur].s0 = t; B[cur].s1 = f;
        addEdge(cur, t); addEdge(cur, f);
    }
}

uint manualPhi(ubyte ty, uint blk, uint a, uint b)      // blk has exactly two predecessors, in edge-list order (b's edge was added last)
{
    if (a == b) return a;
    const save = cur; cur = blk;
    const first = phiops.n; phiops.push(b); phiops.push(a);     // the predecessor list is newest first
    const v = emitRaw(Op.phi, ty, first, 2, 0);
    cur = save;
    phiNext.setLen(ins.n);
    phiNext[v] = B[blk].phiHead; B[blk].phiHead = v;
    statPhis++;
    return v;
}

V lower(uint n)
{
    const nd = &nodes[n];
    V r;
    statNodes++;
    final switch (nd.op)
    {
    case E.const_:
        if (nd.sz == 16 && !(nd.fl & 1)) { r.lo = konst(Ty.i64, nd.off); r.hi = konst(Ty.i64, nd.hi); }
        else if (nd.sz > 8) { funcUnsupported = true; r.lo = konst(Ty.i64, nd.off); }
        else r.lo = konst(tyOf(*nd), nd.off);
        return r;
    case E.nullptr: r.lo = konst(Ty.i64, 0); return r;
    case E.string_: funcUnsupported = true; r.lo = pure_(Op.globaddr, Ty.i64, 0, 1, n); return r;
    case E.relconst: r.lo = symAddr(nd.sym, nd.off); return r;
    case E.var: case E.ind:
    {
        if (nd.op == E.var && nd.sym < 0 && globs[-nd.sym - 1].isFunc) { r.lo = symAddr(nd.sym, nd.off); return r; }
        Addr a; bool isVar;
        return readLvalue(n, a, isVar);
    }
    case E.addr:
    {
        const a = lvalueAddr(n + 1);
        r.lo = a.off ? binop(Op.add, Ty.i64, a.base, konst(Ty.i64, a.off)) : a.base;
        return r;
    }
    case E.eq:
    {
        const lhs = n + 1;
        const l = &nodes[lhs];
        V v = lower(nd.e2);
        if (v.lo == none) { funcUnsupported = true; v.lo = konst(Ty.i64, 0); }
        uint var;
        if (lvalueVar(lhs, var)) { writeLvalue(lhs, v, Addr(), true); return v; }
        if (l.op != E.var && l.op != E.ind) { funcUnsupported = true; lower(lhs); return v; }   // bit fields and the like
        writeLvalue(lhs, v, lvalueAddr(lhs), false);
        return v;
    }
    case E.addass: case E.minass: case E.mulass: case E.divass: case E.modass: case E.shrass: case E.shlass:
    case E.andass: case E.xorass: case E.orass: case E.ashrass: case E.postinc: case E.postdec:
    {
        const lhs = n + 1;
        const l = &nodes[lhs];
        V rhs = lower(nd.e2);
        if ((l.op != E.var && l.op != E.ind) || (nd.sz > 8 && !(nd.fl & 1)) || rhs.lo == none) { funcUnsupported = true; lower(lhs); return rhs; }
        Addr a; bool isVar;
        V old = readLvalue(lhs, a, isVar);
        V nw; nw.lo = arith(nd.op, *nd, old.lo, rhs.lo);
        writeLvalue(lhs, nw, a, isVar);
        return (nd.op == E.postinc || nd.op == E.postdec) ? old : nw;
    }
    case E.negass:
    {
        funcUnsupported = true;
        Addr a; bool isVar; V old = readLvalue(n + 1, a, isVar);
        V nw; nw.lo = pure_(Op.neg, tyOf(*nd), old.lo, 0, 0);
        writeLvalue(n + 1, nw, a, isVar);
        return nw;
    }
    case E.streq:
    {
        const src = lvalueAddr(nd.e2);
        const dst = lvalueAddr(n + 1);
        const d = dst.off ? binop(Op.add, Ty.i64, dst.base, konst(Ty.i64, dst.off)) : dst.base;
        const s = src.off ? binop(Op.add, Ty.i64, src.base, konst(Ty.i64, src.off)) : src.base;
        emitRaw(Op.memcpy, Ty.none, d, s, nd.sz, Fpinned);
        clobberMemory();
        r.lo = d;
        return r;
    }
    case E.add: case E.min: case E.mul: case E.div: case E.mod: case E.shr: case E.shl: case E.and: case E.xor: case E.or: case E.ashr:
    {
        const a = lower(n + 1), b = lower(nd.e2);
        if (a.lo == none || b.lo == none || (nd.sz > 8 && !(nd.fl & 1))) { funcUnsupported = true; r.lo = konst(Ty.i64, 0); r.hi = nd.sz == 16 ? r.lo : none; return r; }
        r.lo = arith(nd.op, *nd, a.lo, b.lo);
        return r;
    }
    case E.le: case E.gt: case E.lt: case E.ge: case E.eqeq: case E.ne:
        r.lo = lowerCompare(n);
        return r;
    case E.not:
    {
        const b = toBool(lower(n + 1), nodes[n + 1]);
        r.lo = isConst(b) ? konst(Ty.i32, !constVal(b)) : ins[b].op == Op.cmp ? pure_(Op.cmp, ins[b].ty, ins[b].a, ins[b].b, condNot(cast(Cond)ins[b].c)) : cmpop(Cond.eq, Ty.i32, b, konst(Ty.i32, 0));
        return r;
    }
    case E.bool_: r.lo = toBool(lower(n + 1), nodes[n + 1]); return r;
    case E.com:
    {
        const a = lower(n + 1);
        r.lo = isConst(a.lo) ? konst(tyOf(*nd), ~constVal(a.lo)) : pure_(Op.not_, tyOf(*nd), a.lo, 0, 0);
        return r;
    }
    case E.neg:
    {
        const a = lower(n + 1);
        if (nd.fl & 1) r.lo = pure_(Op.fneg, tyOf(*nd), a.lo, 0, 0);
        else r.lo = isConst(a.lo) ? konst(tyOf(*nd), 0 - constVal(a.lo)) : pure_(Op.neg, tyOf(*nd), a.lo, 0, 0);
        return r;
    }
    case E.s8_16: case E.s16_32: case E.s32_64:
        r.lo = ext(Op.sext, tyOf(*nd), lower(n + 1).lo, nodes[n + 1].sz * 8); return r;
    case E.u8_16: case E.u16_32: case E.u32_64:
        r.lo = ext(Op.zext, tyOf(*nd), lower(n + 1).lo, nodes[n + 1].sz * 8); return r;
    case E._32_16: case E._16_8: case E._64_32:
    {
        const a = lower(n + 1);
        r.lo = isConst(a.lo) ? konst(tyOf(*nd), constVal(a.lo)) : a.lo;    // consumers use their own width
        return r;
    }
    case E.u64_128: r.lo = lower(n + 1).lo; r.hi = konst(Ty.i64, 0); return r;
    case E.s64_128: r.lo = lower(n + 1).lo; r.hi = binop(Op.sar, Ty.i64, r.lo, konst(Ty.i64, 63)); return r;
    case E._128_64: r.lo = lower(n + 1).lo; return r;
    case E.msw:
    {
        const a = lower(n + 1);
        if (a.hi != none) r.lo = a.hi; else { funcUnsupported = true; r.lo = binop(Op.shr, Ty.i64, a.lo, konst(Ty.i64, 32)); }
        return r;
    }
    case E.pair: r.lo = lower(n + 1).lo; r.hi = lower(nd.e2).lo; return r;
    case E.rpair: r.hi = lower(n + 1).lo; r.lo = lower(nd.e2).lo; return r;
    case E.d_f: case E.f_d: case E.s32_d: case E.d_s32: case E.u32_d: case E.d_u32: case E.s64_d: case E.d_s64: case E.u64_d: case E.d_u64:
        r.lo = pure_(Op.cvt, tyOf(*nd), lower(n + 1).lo, nodes[n + 1].sz | ((nodes[n + 1].fl & 3) << 8), nd.op);
        return r;
    case E.sqrt: case E.abs:
        r.lo = pure_(Op.funary, tyOf(*nd), lower(n + 1).lo, 0, nd.op);
        if (!(nd.fl & 1)) funcUnsupported = true;
        return r;
    case E.comma: lower(n + 1); return lower(nd.e2);
    case E.info: lower(n + 1); return lower(nd.e2);
    case E.ctor: case E.dtor: case E.mark: case E.dctor: case E.ddtor: case E.void_:
        if (arity[nd.rawop] >= 1) lower(n + 1);
        if (arity[nd.rawop] == 2) return lower(nd.e2);
        return r;
    case E.andand: case E.oror:
    {
        const t = newBlock(), f = newBlock(), j = newBlock();
        lowerBranch(n, t, f);
        sealBlock(t); startBlock(t); endBlock(); B[t].term = Term.jmp; B[t].s0 = j; addEdge(t, j);
        sealBlock(f); startBlock(f); endBlock(); B[f].term = Term.jmp; B[f].s0 = j; addEdge(f, j);
        sealBlock(j); startBlock(j);
        if (nd.sz) r.lo = manualPhi(Ty.i32, j, konst(Ty.i32, 1), konst(Ty.i32, 0));
        return r;
    }
    case E.cond:
    {
        const t = newBlock(), f = newBlock(), j = newBlock();
        lowerBranch(n + 1, t, f);
        const colon = nd.e2;
        sealBlock(t); startBlock(t);
        const a = lower(colon + 1);
        endBlock(); const ta = cur; B[ta].term = Term.jmp; B[ta].s0 = j; addEdge(ta, j);
        sealBlock(f); startBlock(f);
        const b = lower(nodes[colon].e2);
        endBlock(); const fb = cur; B[fb].term = Term.jmp; B[fb].s0 = j; addEdge(fb, j);
        sealBlock(j); startBlock(j);
        if (nd.sz && a.lo != none && b.lo != none)
        {
            const ty = nd.sz > 8 ? Ty.i64 : tyOf(*nd);
            r.lo = manualPhi(ty, j, a.lo, b.lo);
            if (a.hi != none && b.hi != none) r.hi = manualPhi(Ty.i64, j, a.hi, b.hi);
        }
        return r;
    }
    case E.call: case E.ucall: case E.callns: case E.ucallns:
        return lowerCall(n);
    case E.halt: case E.memset: case E.memcpy: case E.bt: case E.btst: case E.popcnt: case E.bsf: case E.bsr: case E.bswap: case E.rol: case E.ror: case E.other:
        return lowerOpaque(n);
    case E.colon: case E.colon2: case E.param: case E.strpar:
        funcUnsupported = true;
        return lowerOpaque(n);
    }
}

/// Build SSA for the current function. Returns false if the function is skipped (too large for the dense tables).
bool buildSsa(Func* f)
{
    F = f;
    ins.n = 0; blockOf.n = 0; B.n = 0; edges.n = 0; phiops.n = 0; args.n = 0; swsucc.n = 0; swval.n = 0; argTmp.n = 0;
    funcUnsupported = false;
    if (++hgen == 0) { hstamp[] = 0; hgen = 1; }
    lastStore.blk = none;
    classifySymbols();
    if (cast(ulong)f.nblk * nvar > (1 << 22)) { statSkipped++; return false; }
    if (inblk.length < f.nblk) { inblk.length = f.nblk * 2; predsLeft.length = f.nblk * 2; }
    // slot 0 is a reserved instruction so that 0 is never a real value (helps debugging)
    cur = 0;
    foreach (i; 0 .. f.nblk) { inblk[i] = newBlock(); predsLeft[i] = 0; }
    entry = newBlock();
    foreach (i; 0 .. f.nblk)
    {
        const b = &blks[f.blk0 + i];
        foreach (k; 0 .. b.nsucc) predsLeft[succs[b.succ0 + k]]++;
    }
    // entry: parameters
    sealBlock(entry); startBlock(entry);
    uint nip = 0, nfp = 0;
    uint newParam(ubyte ty) { const k = isFloat(ty) ? nfp++ : nip++; return emitRaw(Op.param, ty, k, 0, nip + nfp - 1, Fpinned); }
    foreach (i; 0 .. f.nsym)
    {
        const s = &syms[f.sym0 + i];
        if (s.sclass < 8 || s.sclass > 11) continue;
        if (symState[i] == 1) writeVar(2 * i, entry, newParam(varTy[2 * i]));
        else if (symState[i] == 2) { writeVar(2 * i, entry, newParam(Ty.i64)); writeVar(2 * i + 1, entry, newParam(Ty.i64)); }
        else if (s.size <= 16 && !(s.fl & (1 | 4)) && s.size)
        {   // lives in memory: spill the incoming registers to its frame slot
            const fa = pure_(Op.frameaddr, Ty.i64, 0, 0, i);
            if (s.size > 8) { store(Ty.i64, Addr(fa, 0), newParam(Ty.i64)); store(Ty.i64, Addr(fa, 8), newParam(Ty.i64)); }
            else store(ityOfSize(s.size), Addr(fa, 0), newParam(ityOfSize(s.size)));
        }
        else if (s.fl & 1) { const fa = pure_(Op.frameaddr, Ty.i64, 0, 0, i); store(varTy[2 * i], Addr(fa, 0), newParam(varTy[2 * i])); }
        else funcUnsupported = true;     // passed in memory
    }
    endBlock();
    B[entry].term = Term.jmp; B[entry].s0 = inblk[0]; addEdge(entry, inblk[0]);
    predsLeft[0]++;         // the edge from the entry block
    void lowered(uint to) { if (--predsLeft[to] == 0) sealBlock(inblk[to]); }
    lowered(0);
    foreach (i; 0 .. f.nblk)
    {
        const b = &blks[f.blk0 + i];
        startBlock(inblk[i]);
        const s0 = b.nsucc > 0 ? inblk[succs[b.succ0]] : none;
        const s1 = b.nsucc > 1 ? inblk[succs[b.succ0 + 1]] : none;
        switch (b.bc)
        {
            case 1:     // goto
                if (b.elem >= 0) lower(b.elem);
                endBlock();
                B[cur].term = Term.jmp; B[cur].s0 = s0; addEdge(cur, s0);
                break;
            case 2:     // iftrue
                lowerBranch(b.elem, s0, s1);
                break;
            case 3:     // ret
                if (b.elem >= 0) lower(b.elem);
                endBlock(); B[cur].term = Term.ret;
                break;
            case 4:     // retexp
            {
                const v = lower(b.elem);
                endBlock(); B[cur].term = Term.retv; B[cur].cond = v.lo; B[cur].retHi = v.hi;
                if (v.lo == none) B[cur].term = Term.ret;
                break;
            }
            case 5:     // exit
                if (b.elem >= 0) lower(b.elem);
                endBlock(); B[cur].term = Term.exit;
                break;
            case 7:     // switch
            {
                const v = lower(b.elem);
                endBlock();
                B[cur].term = Term.sw; B[cur].cond = v.lo; B[cur].s0 = swsucc.n; B[cur].s1 = b.nsucc;
                foreach (k; 0 .. b.nsucc) { swsucc.push(inblk[succs[b.succ0 + k]]); addEdge(cur, inblk[succs[b.succ0 + k]]); swval.push(k && k - 1 < b.nsw ? swvals[b.sw0 + k - 1] : 0); }
                break;
            }
            default:    // exception handling and other block kinds: approximated as a multi-way jump
                funcUnsupported = true;
                if (b.elem >= 0) lower(b.elem);
                endBlock();
                if (b.nsucc == 0) B[cur].term = Term.exit;
                else if (b.nsucc == 1) { B[cur].term = Term.jmp; B[cur].s0 = s0; addEdge(cur, s0); }
                else
                {
                    B[cur].term = Term.sw; B[cur].cond = konst(Ty.i32, 0); B[cur].s0 = swsucc.n; B[cur].s1 = b.nsucc;
                    foreach (k; 0 .. b.nsucc) { swsucc.push(inblk[succs[b.succ0 + k]]); addEdge(cur, inblk[succs[b.succ0 + k]]); swval.push(k); }
                }
                break;
        }
        foreach (k; 0 .. b.nsucc) lowered(succs[b.succ0 + k]);
    }
    foreach (i; 0 .. B.n) if (!B[i].sealed) sealBlock(i);   // unreachable cycles
    phiNext.setLen(ins.n);
    statIns += ins.n;
    return true;
}
