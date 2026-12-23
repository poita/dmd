/**
 * Fast backend kernel: flat SSA intermediate representation, its construction
 * primitives and the passes over it.
 *
 * A function is one array of 16 byte instructions in static single assignment
 * form, built in one pass over the blocks (Braun et al., "Simple and Efficient
 * Construction of Static Single Assignment Form") with constant folding and
 * block-local value numbering as instructions are created. The passes are
 * linear: reverse postorder and dominators, global value numbering with
 * loop-invariant code motion, and liveness marking. Every array is reused from
 * one function to the next.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/kern/ssa.d, backend/kern/ssa.d)
 */

module dmd.backend.kern.ssa;

import core.stdc.stdlib : realloc, calloc;
import core.stdc.string : memset;
import dmd.backend.cc : Srcpos;
import dmd.backend.kern.lower : a64, frameAnchor, frameObjs, outObj;

nothrow:
@nogc:

enum Op : ubyte
{
    nop, copy,          // copy: a = the value this one was replaced with
    konst,              // a,b = low/high 32 bits
    param,              // c = incoming physical register
    ehreg,              // c = physical register holding a value of the unwinder at a landing pad
    kreg, greg,         // a konst / globaddr (same fields) that is kept in a register
    phi,                // a = first operand index in phiops, b = count, c = variable (while incomplete)
    frameaddr,          // c = frame object, a = offset
    globaddr,           // b,c = Symbol*, a = offset
    // pure integer, two operands
    add, sub, mul, and, or, xor, shl, shr, sar, rol, ror,
    umulh, smulh,       // the upper 64 bits of the 128 bit product
    // pure integer, one operand
    neg, not_, bswap, bsf, bsr,
    sext, zext,         // c = source bits
    cmp,                // c = Cond; ty = operand type
    // pure but trapping (never hoisted)
    sdiv, udiv, smod, umod,
    // floating point, two operands
    fadd, fsub, fmul, fdiv,
    fcmp,               // c = Cond, | condNeg for the negation; ty = operand type
    // floating point, one operand
    fneg, fabs, fsqrt,
    cvtff,              // float <-> double; ty = result
    i2f,                // c = source bits (32 or 64), signed
    u2f,                // unsigned 64 bits to floating
    f2i,                // c = 1 if the source is float, else double; ty = result (i32 or i64)
    f2u,                // to unsigned 64 bits; c as f2i
    // pinned
    load,               // a = address, c = offset, b = memory epoch
    store,              // a = address, b = value, c = offset
    call,               // a = first in args (value, location pairs), b = number of pairs, c = index in calls
    callhi,             // a = call, c = physical register of the second result
    memcpy,             // a = dst, b = src, c = size (small, inline)
    tlsaddr,            // b,c = Symbol*: address of a thread local through __tls_get_addr
    trap,
    sel,                // c ? a : b, where c is a value (the third operand)
    // 128 bits (see vec.d); there the operations above are done in each lane (shifts: c = count)
    vdup,               // ty v4, v2: a in every lane
    vlane,              // lane c of a
    viota,              // the lanes of a plus 0, 1, ...
    vminmax,            // AArch64: c = 0 the signed minimum of a and b, 1 the maximum, 2 and 3 the unsigned ones
    vcmp, vfcmp,        // c = Cond (| condNeg): all ones in the lanes where it is true
    // the halves of 64 bits
    fpair,              // x86-64, ty f64: the floats a (low half) and b
    ipair,              // ty i64: the 32 bit integers or floats a (low half) and b
    flow, fhigh,        // ty f32: the low and high half of a, an i64 or (x86-64) f64
}

enum Cond : ubyte { eq, ne, lt, le, gt, ge, ult, ule, ugt, uge }
enum condNeg = 16;      // fcmp: the condition is the negation of the comparison

Cond condNot(Cond c) { static immutable Cond[10] t = [Cond.ne, Cond.eq, Cond.ge, Cond.gt, Cond.le, Cond.lt, Cond.uge, Cond.ugt, Cond.ule, Cond.ult]; return t[c]; }
Cond condSwap(Cond c) { static immutable Cond[10] t = [Cond.eq, Cond.ne, Cond.gt, Cond.ge, Cond.lt, Cond.le, Cond.ugt, Cond.uge, Cond.ult, Cond.ule]; return t[c]; }

enum Ty : ubyte { i8, i16, i32, i64,
    v2 = 4,             // 128 bits, 2 lanes of 64
    v4 = 5,             // 128 bits, 4 lanes of 32 (floats or integers, as the operations say); a floating point register
    f32 = 6, f64 = 7, none = 15 }
bool isVec(ubyte t) { return t == Ty.v4 || t == Ty.v2; }
bool isFloat(ubyte t) { return (t & 4) != 0 && t != Ty.none; }

/// Is the value of instruction v a floating point one? (a comparison has the type of its operands)
bool isFloatVal(uint v) { return isFloat(ins[v].ty) && ins[v].op != Op.fcmp; }

enum : ushort { Flive = 1, Fhoisted = 2, Ffused = 4, Fpinned = 8, Fnospill = 16,
    Foffs = 32,             // an address that a load or store adds an offset to
    Fvolatile = 64 }        // a store that has to be made

struct Ins { Op op; ubyte ty; ushort fl; uint a, b, c; }   // 16 bytes

enum Term : ubyte { none, jmp, br, ret, retv, sw, exit, inv }   // inv: jump after a call that may unwind

struct Blk
{
    uint ghost;         // an unreachable block after a call that does not return: the block of the call, else none
    uint first, last;       // instructions [first, last) created while this block was current
    uint phiHead;           // phis, linked through phiNext
    uint predHead;          // predecessor edges, linked through edges[].next
    uint npred;
    uint hoistHead, hoistTail;  // instructions hoisted into this block, linked through hoistNext
    Term term; bool sealed; bool reach;
    uint cond;              // br: condition; retv: value; sw: value
    uint s0, s1;            // successors; sw, inv: s0 = first index in swsucc, s1 = count
                            // inv: the first is where the call returns to, the others are the
                            // handlers, innermost first, with the catch block (block*) or 0 in swval
    uint retHi;
    ubyte retHfaN, retHfaEsz;   // AArch64 retv: cond is the address of retHfaN floating point values of retHfaEsz bytes to return
    uint rpo, idom, loop;   // loop: innermost loop header (block id) or none
    uint memEpoch;
}
struct Edge { uint from, next; }

enum uint none = uint.max;

/// pragma(inline, true) on functions with loops or a lone `if` is an error
/// (not a warning) in old host compilers such as the dmd 2.079 bootstrap.
enum kernForceInline = __VERSION__ >= 2100;

/// Growable array, never shrunk, so that there is no allocation in the steady state
struct Vec(T)
{
  nothrow: @nogc:
    T* p; uint n, cap;
    ref T opIndex(size_t i) { pragma(inline, true); return p[i]; }
    uint push(T v) { static if (kernForceInline) pragma(inline, true); if (n == cap) grow(n + 1); p[n] = v; return n++; }
    void grow(uint need)
    {
        cap = cap ? cap * 2 : 1024;
        while (cap < need) cap *= 2;
        p = cast(T*)realloc(p, cap * T.sizeof);
        if (!p) assert(0);
    }
    void setLen(uint len) { pragma(inline, true); if (len > cap) grow(len); n = len; }
    T[] opSlice() { return p[0 .. n]; }
}

/// Result registers and target of a call
struct CallInfo
{
    void* sym;          // Symbol* of the callee, or null: target is the value `target`
    uint target;
    ubyte reg1, reg2;   // result registers, noReg if none
    ubyte nxmm;         // variadic: number of XMM registers used
    bool variadic;
    ubyte hfaN, hfaEsz; // AArch64: the result is hfaN floating point registers of hfaEsz bytes, stored to hfaObj
    uint hfaObj;        // the frame object
    uint epoch;         // memory epoch of its block before the call
    bool inTry;         // the call ends its block, which the handlers around it are successors of
}
enum ubyte noReg = 0xFF;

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
    Vec!CallInfo calls;
    Vec!uint swsucc; Vec!long swval;
    Vec!uint curdef;         // [block * nvar + var]
    Vec!ubyte varTy;         // per variable
    uint nvar, cur, entry;
    // hash table for value numbering
    uint* htab, hstamp; uint hgen, hcount;
    // analysis
    Vec!uint rpoList;        // reachable blocks in reverse postorder
    Vec!uint loopEnd;        // per block: for loop headers, the largest rpo index of a block in the loop
    Vec!uint loopItems, itemNext, itemTail, loopMark;  // analyzeCfg: lists of the blocks and inner loops of each loop
    bool irreducibleCfg;
    bool kernNoRetOrder;
    bool kernThenFirst;     // experiment: lay out the first successor of a branch right behind it
    Vec!bool headerExitOnly;    // per block: for loop headers, no other block of the loop leaves it
    Vec!uint loopParent;     // per block: for loop headers, the enclosing loop header
    Vec!uint hfaRetVal;      // per block, 4 each: the values a retHfaN return gives in registers, or none (then from memory)
    Vec!uint preheader;      // per block: for loop headers, the block to hoist into, or none
    Vec!uint work;
    Vec!uint uses;           // per instruction: uses by live instructions
    Vec!uint addrUses;       // per instruction: uses as the address of a load or store
    Vec!ubyte dfsState; Vec!uint dfsStack; Vec!uint dfsIter;
}

enum HBITS = 16;
enum HMASK = (1 << HBITS) - 1;

void hashReset()
{
    if (!htab)
    {
        htab = cast(uint*)calloc(1 << HBITS, uint.sizeof);
        hstamp = cast(uint*)calloc(1 << HBITS, uint.sizeof);
        if (!htab || !hstamp) assert(0);
    }
    if (++hgen == 0) { memset(hstamp, 0, uint.sizeof << HBITS); hgen = 1; }
    hcount = 0;
}

/// Start a new function
void ssaReset(uint nvars)
{
    lineOf.n = 0; linePos.n = 0; curLine = 0; storeEpoch.n = 0;
    forgetRemainders();
    ins.n = 0; blockOf.n = 0; B.n = 0; edges.n = 0; phiops.n = 0; args.n = 0; calls.n = 0; swsucc.n = 0; swval.n = 0;
    nvar = nvars;
    hashReset();
    foreach (ref ls; lastStores) ls.blk = none;
    cur = 0;
}

// ---------------------------------------------------------------- operator properties

private enum : ubyte { PB = 1, PPURE = 2, PHOIST = 4 }
private ubyte opProp(Op op)
{
    switch (op)
    {
        case Op.add: case Op.sub: case Op.mul: case Op.and: case Op.or: case Op.xor:
        case Op.shl: case Op.shr: case Op.sar: case Op.rol: case Op.ror: case Op.umulh: case Op.smulh:
        case Op.cmp: case Op.fadd: case Op.fsub: case Op.fmul: case Op.fdiv: case Op.fcmp: case Op.fpair: case Op.ipair: case Op.vminmax: case Op.vcmp: case Op.vfcmp:
            return PB | PPURE | PHOIST;
        case Op.neg: case Op.not_: case Op.bswap: case Op.bsf: case Op.bsr: case Op.sext: case Op.zext: case Op.vdup:
        case Op.fneg: case Op.fabs: case Op.fsqrt: case Op.cvtff: case Op.i2f: case Op.u2f: case Op.f2i: case Op.f2u:
        case Op.flow: case Op.fhigh: case Op.vlane: case Op.viota:
            return PPURE | PHOIST;
        case Op.sdiv: case Op.udiv: case Op.smod: case Op.umod:
            return PB | PPURE;
        case Op.store: case Op.memcpy:
            return PB;
        case Op.sel:
            return PB | PPURE;
        default:
            return 0;
    }
}
private immutable ubyte[Op.max + 1] opProps = () { ubyte[Op.max + 1] t; foreach (i; 0 .. Op.max + 1) t[i] = opProp(cast(Op)i); return t; }();

bool hasB(Op op) { pragma(inline, true); return (opProps[op] & PB) != 0; }
bool isPureOp(Op op) { pragma(inline, true); return (opProps[op] & PPURE) != 0; }
bool isHoistable(Op op) { pragma(inline, true); return (opProps[op] & PHOIST) != 0; }
bool isVirtual(Op op) { pragma(inline, true); return op == Op.konst || op == Op.frameaddr || op == Op.globaddr; }

// ---------------------------------------------------------------- instruction creation

uint resolve(uint v) { static if (kernForceInline) pragma(inline, true); while (v != none && ins[v].op == Op.copy) v = ins[v].a; return v; }

uint emitRaw(Op op, ubyte ty, uint a, uint b, uint c, ushort fl = 0)
{
    static if (kernForceInline) pragma(inline, true);
    const v = ins.push(Ins(op, ty, fl, a, b, c));
    blockOf.push(cur);
    if (dbgLines) lineOf.push(curLine);
    return v;
}

/* Line numbers for debug info: each instruction is made for a source position, which
 * the code generator notes where it emits the instruction. No instruction is added, so
 * the code is the same with and without debug info.
 */
__gshared
{
    bool dbgLines;              // source positions are recorded for this function
    uint curLine;               // index + 1 in linePos of the position instructions are made for; 0: none
    Vec!uint lineOf;            // per instruction: as curLine
    Vec!Srcpos linePos;
}

void setLine(ref const Srcpos sp)
{
    if (!dbgLines || !sp.Slinnum) return;
    if (linePos.n)
    {
        auto l = &linePos[linePos.n - 1];
        if (l.Slinnum == sp.Slinnum && l.Sfilename is sp.Sfilename) { curLine = linePos.n; return; }
    }
    linePos.push(cast(Srcpos)sp);
    curLine = linePos.n;
}

uint hashKey(Op op, ubyte ty, uint a, uint b, uint c)
{
    pragma(inline, true);
    ulong h = (cast(ulong)a * 0x9E3779B97F4A7C15UL) ^ (cast(ulong)b * 0xC2B2AE3D27D4EB4FUL) ^ (cast(ulong)c * 0x165667B19E3779F9UL) ^ (op | (ty << 8));
    h ^= h >> 29; h *= 0xBF58476D1CE4E5B9UL;
    return cast(uint)(h >> (64 - HBITS));
}

/// Find or create a pure instruction. During construction reuse is restricted to the current block
/// (global reuse is decided by the GVN pass, which knows the dominator tree).
uint pure_(Op op, ubyte ty, uint a, uint b, uint c)
{
    if (hcount > (1 << (HBITS - 1)))
        hashReset();        // forget: only costs missed reuse
    uint h = hashKey(op, ty, a, b, c);
    for (;; h = (h + 1) & HMASK)
    {
        if (hstamp[h] != hgen) break;
        const w = htab[h];
        const i = &ins[w];
        if (i.op == op && i.ty == ty && i.a == a && i.b == b && i.c == c)
        {
            if (blockOf[w] == cur || isVirtual(op)) return w;
            htab[h] = emitRaw(op, ty, a, b, c);     // a later definition replaces the entry
            return htab[h];
        }
    }
    const v = emitRaw(op, ty, a, b, c);
    hstamp[h] = hgen; htab[h] = v; hcount++;
    return v;
}

uint konst(ubyte ty, ulong val)
{
    if (ty == Ty.i32 || ty == Ty.f32) val &= 0xFFFF_FFFF; else if (ty == Ty.i16) val &= 0xFFFF; else if (ty == Ty.i8) val &= 0xFF;
    return pure_(Op.konst, ty, cast(uint)val, cast(uint)(val >> 32), 0);
}
/// Whether x and y are the same value: the same instruction or equal constants
bool sameValue(uint x, uint y)
{
    x = resolve(x); y = resolve(y);
    return x == y || (isConst(x) && isConst(y) && ins[x].ty == ins[y].ty && constVal(x) == constVal(y));
}
bool isConst(uint v) { pragma(inline, true); return ins[v].op == Op.konst; }
ulong constVal(uint v) { pragma(inline, true); return ins[v].a | (cast(ulong)ins[v].b << 32); }
long sconstVal(uint v)
{
    const u = constVal(v);
    switch (ins[v].ty) { case Ty.i8: return cast(byte)u; case Ty.i16: return cast(short)u; case Ty.i32: return cast(int)u; default: return cast(long)u; }
}

/// What the constant v is to an operation on the type ty, sign-extended. One of a narrower type is what its register
/// holds, the upper bits clear: the zero-extension of a value that turned out to be constant may be gone already.
long sconstVal(uint v, ubyte ty)
{
    const u = constVal(v);
    switch (ty) { case Ty.i8: return cast(byte)u; case Ty.i16: return cast(short)u; case Ty.i32: return cast(int)u; default: return ins[v].ty == Ty.i32 ? cast(uint)u : cast(long)u; }
}

private uint bsfU(ulong v) { import core.bitop : bsf; return bsf(v); }

/// Binary integer operation with folding and algebraic simplification
uint binop(Op op, ubyte ty, uint a, uint b)
{
    const bits = 8u << (ty & 3);
    // constants take the type of the operation
    if (isConst(a) && ins[a].ty != ty) a = konst(ty, constVal(a));
    if (isConst(b) && ins[b].ty != ty) b = konst(ty, constVal(b));
    if (isConst(a) && isConst(b))
    {
        const x = constVal(a), y = constVal(b); const sx = sconstVal(a), sy = sconstVal(b);
        ulong r; bool ok = true;
        switch (op)
        {
            case Op.add: r = x + y; break;
            case Op.sub: r = x - y; break;
            case Op.mul: r = x * y; break;
            case Op.and: r = x & y; break;
            case Op.or: r = x | y; break;
            case Op.xor: r = x ^ y; break;
            case Op.shl: if (y < bits) r = x << y; else ok = false; break;
            case Op.shr: if (y < bits) r = x >> y; else ok = false; break;
            case Op.sar: if (y < bits) r = cast(ulong)(sx >> y); else ok = false; break;
            case Op.sdiv: if (sy == 0 || (sy == -1 && sx == (bits == 64 ? long.min : -(1L << (bits - 1))))) ok = false; else r = cast(ulong)(sx / sy); break;
            case Op.udiv: if (y == 0) ok = false; else r = x / y; break;
            case Op.smod: if (sy == 0 || sy == -1) ok = false; else r = cast(ulong)(sx % sy); break;
            case Op.umod: if (y == 0) ok = false; else r = x % y; break;
            default: ok = false;
        }
        if (ok) return konst(ty, r);
    }
    if ((op == Op.or || op == Op.xor || op == Op.add) && ty >= Ty.i32 && !isConst(a) && !isConst(b))
    {   // (x << c) | (x >> (bits - c)) => rol(x, c)
        auto p = &ins[a], q = &ins[b];
        if (p.op == Op.shr && q.op == Op.shl) { auto t = p; p = q; q = t; }
        if (p.op == Op.shl && q.op == Op.shr && p.a == q.a && p.ty == ty && q.ty == ty && isConst(p.b) && isConst(q.b)
            && constVal(p.b) + constVal(q.b) == bits && constVal(p.b) != 0 && constVal(q.b) != 0)
            return pure_(Op.rol, ty, p.a, p.b, 0);
        /* by a variable s: (x << s) | (x >> (bits - s)) => rol(x, s), (x >> s) | (x << (bits - s)) => ror(x, s),
         * and the same with (-s & (bits - 1)) for (bits - s), as the optimizer has them (only for |)
         */
        bool other(uint t, uint sh)
        {
            const ti = &ins[t];
            if (ti.op == Op.sub && isConst(ti.a) && constVal(ti.a) == bits && resolve(ti.b) == resolve(sh)) return true;
            if (ti.op == Op.and && isConst(ti.b) && constVal(ti.b) == bits - 1 && ins[ti.a].op == Op.neg && resolve(ins[ti.a].a) == resolve(sh)) return true;
            return false;
        }
        if (op == Op.or && p.op != q.op && (p.op == Op.shl || p.op == Op.shr) && (q.op == Op.shl || q.op == Op.shr) &&
            p.a == q.a && p.ty == ty && q.ty == ty && !isConst(p.b) && !isConst(q.b))
        {
            if (other(q.b, p.b)) return pure_(p.op == Op.shl ? Op.rol : Op.ror, ty, p.a, p.b, 0);
            if (other(p.b, q.b)) return pure_(q.op == Op.shl ? Op.rol : Op.ror, ty, q.a, q.b, 0);
        }
    }
    const commut = op == Op.add || op == Op.mul || op == Op.and || op == Op.or || op == Op.xor;
    if (commut && (isConst(a) || (!isConst(b) && a > b))) { const t = a; a = b; b = t; }   // canonical order: constant last
    if (isConst(b))
    {
        const y = constVal(b);
        if (op == Op.xor && y == 1)
        {   // !(a < b) => a >= b
            if (ins[a].op == Op.cmp) return pure_(Op.cmp, ins[a].ty, ins[a].a, ins[a].b, condNot(cast(Cond)ins[a].c));
            if (ins[a].op == Op.fcmp) return pure_(Op.fcmp, ins[a].ty, ins[a].a, ins[a].b, ins[a].c ^ condNeg);
        }
        switch (op)
        {
            case Op.add: case Op.sub: case Op.or: case Op.xor: case Op.shl: case Op.shr: case Op.sar: case Op.rol: case Op.ror:
                if (y == 0) return a;
                break;
            case Op.mul:
                if (y == 1) return a;
                if (y == 0) return b;
                if ((y & (y - 1)) == 0) return binop(Op.shl, ty, a, konst(ty, bsfU(y)));
                break;
            case Op.udiv:
                if (y == 1) return a;
                if (y && (y & (y - 1)) == 0 && ty >= Ty.i32) return binop(Op.shr, ty, a, konst(ty, bsfU(y)));
                goto case Op.smod;
            case Op.umod:
                if (y && (y & (y - 1)) == 0 && ty >= Ty.i32) return binop(Op.and, ty, a, konst(ty, y - 1));
                goto case Op.smod;
            case Op.sdiv:
                if (y == 1) return a;
                goto case Op.smod;
            case Op.smod:
            {
                const r = divByConst(op, ty, a, y);
                if (r != none) return r;
                break;
            }
            case Op.and:
                if (y == 0) return b;
                if (y == (bits == 64 ? ulong.max : (1UL << bits) - 1)) return a;
                // the result of a comparison is 0 or 1
                if ((y & 1) && (ins[a].op == Op.cmp || ins[a].op == Op.fcmp)) return a;
                break;
            default: break;
        }
        if (op == Op.shr && y == bits - 1 && ins[a].op == Op.sar && ins[a].ty == ty) return binop(op, ty, ins[a].a, b);     // (the sign)
        // (x + c1) + c2 => x + (c1 + c2)
        if ((op == Op.add || op == Op.sub) && ins[a].op == Op.add && isConst(ins[a].b) && ins[a].ty == ty)
        {
            const c1 = constVal(ins[a].b);
            return binop(Op.add, ty, ins[a].a, konst(ty, op == Op.add ? c1 + y : c1 - y));
        }
        if (op == Op.sub) return binop(Op.add, ty, a, konst(ty, 0 - y));   // canonicalise x - c => x + (-c)
    }
    if (a == b)
    {
        if (op == Op.sub || op == Op.xor) return konst(ty, 0);
        if (op == Op.and || op == Op.or) return a;
    }
    return pure_(op, ty, a, b, 0);
}

uint cmpop(Cond c, ubyte ty, uint a, uint b)
{
    if (isConst(a) && ins[a].ty != ty) a = konst(ty, constVal(a));
    if (isConst(b) && ins[b].ty != ty) b = konst(ty, constVal(b));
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
        return konst(Ty.i32, r);
    }
    if (isConst(a)) { const t = a; a = b; b = t; c = condSwap(c); }
    if (a == b) return konst(Ty.i32, c == Cond.eq || c == Cond.le || c == Cond.ge || c == Cond.ule || c == Cond.uge);
    // unsigned comparisons with zero
    if (isConst(b) && constVal(b) == 0)
    {
        if (c == Cond.ugt) c = Cond.ne;
        else if (c == Cond.ule) c = Cond.eq;
        else if (c == Cond.uge) return konst(Ty.i32, 1);
        else if (c == Cond.ult) return konst(Ty.i32, 0);
    }
    // (x ^ k) == 0 => x == k
    if (isConst(b) && constVal(b) == 0 && (c == Cond.ne || c == Cond.eq) && ins[a].op == Op.xor && ins[a].ty == ty && isConst(ins[a].b))
        return cmpop(c, ty, ins[a].a, ins[a].b);
    // (cmp x) != 0 => cmp x ; (cmp x) == 0 => !cmp x
    if (isConst(b) && constVal(b) == 0 && (c == Cond.ne || c == Cond.eq))
    {
        if (ins[a].op == Op.cmp)
        {
            if (c == Cond.ne) return a;
            return pure_(Op.cmp, ins[a].ty, ins[a].a, ins[a].b, condNot(cast(Cond)ins[a].c));
        }
        if (ins[a].op == Op.fcmp)
        {
            if (c == Cond.ne) return a;
            return pure_(Op.fcmp, ins[a].ty, ins[a].a, ins[a].b, ins[a].c ^ condNeg);
        }
    }
    if (isConst(b) && constVal(b) == 0 && (c == Cond.ne || c == Cond.eq) && ins[a].op == Op.sub)
    {
        const t = divisible(c, ty, a);
        if (t != none) return t;
    }
    // x - ((x + ...) >> k << k) == 0, a signed remainder of a division by 2^k => (x & (2^k - 1)) == 0
    if (isConst(b) && constVal(b) == 0 && (c == Cond.ne || c == Cond.eq) && ins[a].op == Op.sub && ins[a].ty == ty)
    {
        const x = ins[a].a, m = &ins[ins[a].b];
        if (m.op == Op.shl && isConst(m.b) && ins[m.a].op == Op.sar && isConst(ins[m.a].b) && constVal(m.b) == constVal(ins[m.a].b))
        {
            const k = cast(uint)constVal(m.b), t = &ins[ins[m.a].a];
            const bits = ty == Ty.i64 ? 64 : 32;
            bool isBias(uint w, uint of)
            {
                if (ins[w].op != Op.shr || !isConst(ins[w].b) || constVal(ins[w].b) != bits - k) return false;
                if (k == 1 && ins[w].a == of) return true;      // (the sign, see binop)
                const g = &ins[ins[w].a];
                return g.op == Op.sar && isConst(g.b) && constVal(g.b) == bits - 1 && g.a == of;
            }
            if (k && k < bits - 1 && t.op == Op.add && t.ty == ty && ((t.a == x && isBias(t.b, x)) || (t.b == x && isBias(t.a, x))))
                return cmpop(c, ty, binop(Op.and, ty, x, konst(ty, (1UL << k) - 1)), b);
        }
    }
    // ((x > y) - (x < y)) rel 0 => x rel y: the result of a three-way comparison is only tested
    if (isConst(b) && constVal(b) == 0 && c <= Cond.ge && ins[a].op == Op.sub)
    {
        const p = &ins[ins[a].a], q = &ins[ins[a].b];
        if (p.op == Op.cmp && q.op == Op.cmp && p.ty == q.ty && p.a == q.a && p.b == q.b)
        {
            const uns = p.c == Cond.ugt || p.c == Cond.ult;
            static immutable Cond[6] u = [Cond.eq, Cond.ne, Cond.ult, Cond.ule, Cond.ugt, Cond.uge];
            if ((p.c == Cond.gt && q.c == Cond.lt) || (p.c == Cond.ugt && q.c == Cond.ult))
                return cmpop(uns ? u[c] : c, p.ty, p.a, p.b);
            if ((p.c == Cond.lt && q.c == Cond.gt) || (p.c == Cond.ult && q.c == Cond.ugt))
                return cmpop(uns ? u[c] : c, p.ty, p.b, p.a);
        }
    }
    return pure_(Op.cmp, ty, a, b, c);
}

// Division by a constant as a multiplication by its reciprocal (Hacker's Delight, chapter 10)
struct Magic { ulong m; uint s; bool add; }

/// For unsigned division by d (not a power of two) of `bits` wide values
Magic magicU(ulong d, uint bits)
{
    const ulong ones = bits == 64 ? ulong.max : (1UL << bits) - 1;
    const ulong top = 1UL << (bits - 1);
    Magic mg;
    const ulong nc = ones - ((0 - d) & ones) % d;
    uint p = bits - 1;
    ulong q1 = top / nc, r1 = top - q1 * nc;
    ulong q2 = (top - 1) / d, r2 = (top - 1) - q2 * d;
    ulong delta;
    do
    {
        p++;
        if (r1 >= nc - r1) { q1 = (2 * q1 + 1) & ones; r1 = (2 * r1 - nc) & ones; }
        else { q1 = (2 * q1) & ones; r1 = (2 * r1) & ones; }
        if (r2 + 1 >= d - r2)
        {
            if (q2 >= top - 1) mg.add = true;
            q2 = (2 * q2 + 1) & ones; r2 = (2 * r2 + 1 - d) & ones;
        }
        else
        {
            if (q2 >= top) mg.add = true;
            q2 = (2 * q2) & ones; r2 = (2 * r2 + 1) & ones;
        }
        delta = d - 1 - r2;
    } while (p < 2 * bits && (q1 < delta || (q1 == delta && r1 == 0)));
    mg.m = (q2 + 1) & ones;
    mg.s = p - bits;
    return mg;
}

/// For signed division by d (not 0, 1 or -1) of `bits` wide values; m is the multiplier as a bits wide two's complement number
Magic magicS(long d, uint bits)
{
    const ulong ones = bits == 64 ? ulong.max : (1UL << bits) - 1;
    const ulong two = 1UL << (bits - 1);
    Magic mg;
    const ulong ad = d < 0 ? 0 - cast(ulong)d : cast(ulong)d;
    const ulong t = two + (d < 0);
    const ulong anc = t - 1 - t % ad;
    uint p = bits - 1;
    ulong q1 = two / anc, r1 = two - q1 * anc;
    ulong q2 = two / ad, r2 = two - q2 * ad;
    ulong delta;
    do
    {
        p++;
        q1 = (2 * q1) & ones; r1 = (2 * r1) & ones;
        if (r1 >= anc) { q1 = (q1 + 1) & ones; r1 -= anc; }
        q2 = (2 * q2) & ones; r2 = (2 * r2) & ones;
        if (r2 >= ad) { q2 = (q2 + 1) & ones; r2 -= ad; }
        delta = ad - r2;
    } while (q1 < delta || (q1 == delta && r1 == 0));
    mg.m = (q2 + 1) & ones;
    if (d < 0) mg.m = (0 - mg.m) & ones;
    mg.s = p - bits;
    return mg;
}

__gshared bool kernNoMagic;

/// a / y or a % y for a constant y, without a division instruction. Gives none when it stays one.
uint divByConst(Op op, ubyte ty, uint a, ulong y)
{
    if ((ty != Ty.i32 && ty != Ty.i64) || kernNoMagic) return none;
    const bits = ty == Ty.i64 ? 64u : 32u;
    const signed = op == Op.sdiv || op == Op.smod;
    const mod = op == Op.smod || op == Op.umod;
    uint k(ulong v) { return konst(Ty.i64, v); }
    uint q;
    if (!signed)
    {
        const ulong d = bits == 32 ? cast(uint)y : y;
        if (d < 2 || (d & (d - 1)) == 0) return none;
        const mg = magicU(d, bits);
        if (bits == 32)
        {
            const x = ext(Op.zext, Ty.i64, a, 32);
            const prod = binop(Op.mul, Ty.i64, x, k(mg.m));
            if (!mg.add) q = binop(Op.shr, Ty.i64, prod, k(32 + mg.s));
            else
            {
                const t = binop(Op.shr, Ty.i64, prod, k(32));
                q = binop(Op.shr, Ty.i64, binop(Op.add, Ty.i64, binop(Op.shr, Ty.i64, binop(Op.sub, Ty.i64, x, t), k(1)), t), k(mg.s - 1));
            }
        }
        else
        {
            const t = pure_(Op.umulh, Ty.i64, a, k(mg.m), 0);
            if (!mg.add) q = binop(Op.shr, Ty.i64, t, k(mg.s));
            else q = binop(Op.shr, Ty.i64, binop(Op.add, Ty.i64, binop(Op.shr, Ty.i64, binop(Op.sub, Ty.i64, a, t), k(1)), t), k(mg.s - 1));
        }
    }
    else
    {
        const long d = bits == 32 ? cast(int)y : cast(long)y;
        if (d == 0 || d == 1 || d == -1 || d == long.min || (bits == 32 && d == int.min)) return none;
        const x = bits == 32 ? ext(Op.sext, Ty.i64, a, 32) : a;
        if (d > 0 && (d & (d - 1)) == 0)
        {   // a power of two: round towards zero
            const sh = bsfU64(d);
            const bias = binop(Op.shr, ty, binop(Op.sar, ty, a, konst(ty, bits - 1)), konst(ty, bits - sh));
            q = binop(Op.sar, ty, binop(Op.add, ty, a, bias), konst(ty, sh));
        }
        else
        {
            const mg = magicS(d, bits);
            const long m = bits == 32 ? cast(int)mg.m : cast(long)mg.m;
            uint t = bits == 32 ? binop(Op.sar, Ty.i64, binop(Op.mul, Ty.i64, x, k(cast(ulong)m)), k(32))
                                : pure_(Op.smulh, Ty.i64, x, k(cast(ulong)m), 0);
            if (d > 0 && m < 0) t = binop(Op.add, Ty.i64, t, x);
            if (d < 0 && m > 0) t = binop(Op.sub, Ty.i64, t, x);
            if (mg.s) t = binop(Op.sar, Ty.i64, t, k(mg.s));
            q = binop(Op.add, Ty.i64, t, binop(Op.shr, Ty.i64, t, k(63)));
        }
    }
    if (!mod) return q;
    const r = binop(Op.sub, ty, a, binop(Op.mul, ty, q, konst(ty, y)));
    if (ins[r].op == Op.sub) remainders[remainderNext++ % remainders.length] = Remainder(r, a, ins[r].b, signed, y);
    return r;
}

/// The last remainders of divisions by constants, for divisible()
private struct Remainder { uint r = none, a, b; bool signed; ulong y; }
private __gshared Remainder[8] remainders;
private __gshared uint remainderNext;
void forgetRemainders() { foreach (ref m; remainders) m.r = none; }

/* Whether r, a remainder, is zero (c == Cond.eq) or not (Cond.ne), without the division: a multiple
 * of an odd d times the inverse of d modulo 2^bits is the quotient, all other numbers give more than
 * the largest quotient (Hacker's Delight, 10-17). Gives none when r is no remainder.
 */
private uint divisible(Cond c, ubyte ty, uint r)
{
    foreach (ref m; remainders)
    {
        if (m.r != r || ins[r].op != Op.sub || ins[r].ty != ty || ins[r].a != m.a || ins[r].b != m.b) continue;
        const bits = ty == Ty.i64 ? 64u : 32u;
        const ulong ones = ulong.max >> (64 - bits);
        ulong d = m.y & ones;
        if (m.signed && (d >> (bits - 1))) d = (0 - d) & ones;      // the sign of the divisor does not matter
        const sh = bsfU64(d);
        const d0 = d >> sh;
        if (d0 == 1) return none;
        ulong inv = d0;                     // right in 3 bits, each step doubles them
        foreach (_; 0 .. 5) inv *= 2 - d0 * inv;
        uint x = binop(Op.mul, ty, m.a, konst(ty, inv & ones));
        ulong most = ones / d;
        if (m.signed)
        {
            const ulong mid = ((ones >> 1) / d0) >> sh << sh;
            x = binop(Op.add, ty, x, konst(ty, mid));
            most = mid * 2 >> sh;
        }
        if (sh) x = binop(Op.ror, ty, x, konst(ty, sh));
        return cmpop(c == Cond.eq ? Cond.ule : Cond.ugt, ty, x, konst(ty, most));
    }
    return none;
}

uint bsfU64(ulong v) { import core.bitop : bsf; return bsf(v); }

/// The value v, known to be 0 or 1, negated
uint notBool(uint b)
{
    if (isConst(b)) return konst(Ty.i32, !constVal(b));
    if (ins[b].op == Op.cmp) return pure_(Op.cmp, ins[b].ty, ins[b].a, ins[b].b, condNot(cast(Cond)ins[b].c));
    if (ins[b].op == Op.fcmp) return pure_(Op.fcmp, ins[b].ty, ins[b].a, ins[b].b, ins[b].c ^ condNeg);
    return cmpop(Cond.eq, Ty.i32, b, konst(Ty.i32, 0));
}

uint ext(Op op, ubyte ty, uint a, uint fromBits)
{
    if (fromBits >= (8u << (ty & 3))) return a;     // nothing to extend
    if (isConst(a))
    {
        ulong x = constVal(a);
        if (fromBits < 64) { x &= (1UL << fromBits) - 1; if (op == Op.sext && (x >> (fromBits - 1)) & 1) x |= ~((1UL << fromBits) - 1); }
        return konst(ty, x);
    }
    {
        auto j = &ins[a];
        // an extension of an extension from no more bits: extend the original value once
        if ((j.op == Op.zext || (j.op == Op.sext && op == Op.sext)) && j.c <= fromBits)
            return pure_(j.c == fromBits ? op : j.op, ty, j.a, 0, j.c);     // (the sign bit of the same width counts)
        // the bits are clear already
        if (op == Op.zext && j.op == Op.and && j.ty >= Ty.i32 && isConst(j.b) && fromBits < 64 && (constVal(j.b) >> fromBits) == 0) return a;
        // narrow loads are zero-extended to the full register by the emitter
        if (op == Op.zext && j.op == Op.load && !isFloat(j.ty) && (8u << (j.ty & 3)) <= fromBits && fromBits < 64) return a;
        // so are the results of comparisons
        if (op == Op.zext && (j.op == Op.cmp || j.op == Op.fcmp)) return a;
    }
    return pure_(op, ty, a, 0, fromBits);
}

// ---------------------------------------------------------------- blocks and variables (Braun et al.)

uint newBlock()
{
    Blk b; b.phiHead = none; b.predHead = none; b.hoistHead = none; b.hoistTail = none; b.loop = none; b.idom = none; b.rpo = none; b.retHi = none; b.ghost = none;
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

private uint newPhi(uint blk, uint var)
{
    const save = cur; cur = blk;
    const v = emitRaw(Op.phi, varTy[var], 0, 0, var);
    cur = save;
    phiNext.setLen(ins.n);
    phiNext[v] = B[blk].phiHead; B[blk].phiHead = v;
    return v;
}

uint readVar(uint var, uint blk)
{
    const v = curdef[blk * nvar + var];
    if (v != none) return resolve(v);
    return readVarRec(var, blk);
}

private __gshared uint rvDepth;         // readVarRec calls under way through one predecessor

private bool singlePredCycle(uint var, uint blk)
{
    uint x = edges[B[blk].predHead].from;
    foreach (_; 0 .. B.n)
    {
        if (x == blk) return true;
        if (curdef[x * nvar + var] != none || !B[x].sealed || B[x].npred != 1) return false;
        x = edges[B[x].predHead].from;
    }
    return false;
}

private uint readVarRec(uint var, uint blk)
{
    uint val;
    if (!B[blk].sealed)
        val = newPhi(blk, var);                         // incomplete: operands are added when the block is sealed
    else if (B[blk].npred == 1)
    {
        /* a cycle of blocks with one predecessor each, none defining var, is not reached (a constant
         * condition took away the way in): any value does there. Looked for only in long chains.
         */
        if (rvDepth >= 64 && singlePredCycle(var, blk)) val = konst(varTy[var], 0);
        else
        {
            rvDepth++;
            val = readVar(var, edges[B[blk].predHead].from);
            rvDepth--;
        }
    }
    else if (B[blk].npred == 0)
        val = B[blk].ghost != none ? readVar(var, B[blk].ghost)     // not reached: as where it would have come from
                                   : konst(varTy[var], 0);          // read of an uninitialised variable
    else
    {
        const phi = newPhi(blk, var);
        writeVar(var, blk, phi);
        val = addPhiOperands(var, phi);
    }
    writeVar(var, blk, val);
    return val;
}

private uint addPhiOperands(uint var, uint phi)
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
    return same;
}

void sealBlock(uint blk)
{
    B[blk].sealed = true;
    for (uint p = B[blk].phiHead; p != none; p = phiNext[p])
        if (ins[p].op == Op.phi && ins[p].b == 0)
            addPhiOperands(ins[p].c, p);
}

/// A phi in blk, which has exactly two predecessors: a comes along the edge added first, b along the one added last
uint manualPhi(ubyte ty, uint blk, uint a, uint b)
{
    if (a == b) return a;
    const save = cur; cur = blk;
    const first = phiops.n; phiops.push(b); phiops.push(a);     // the predecessor list is newest first
    const v = emitRaw(Op.phi, ty, first, 2, 0);
    cur = save;
    phiNext.setLen(ins.n);
    phiNext[v] = B[blk].phiHead; B[blk].phiHead = v;
    return v;
}

// ---------------------------------------------------------------- memory

struct Addr { uint base; int off; }
Addr splitAddr(uint a)
{
    const i = &ins[a];
    if (i.op == Op.add && isConst(i.b)) { const c = sconstVal(i.b, i.ty); if (c == cast(int)c) return Addr(i.a, cast(int)c); }
    return Addr(a, 0);
}
uint joinAddr(Addr a) { return a.off ? binop(Op.add, Ty.i64, a.base, konst(Ty.i64, cast(ulong)cast(long)a.off)) : a.base; }

// Loads within a block are value numbered against the block's memory epoch; a store forwards its value.
struct LastStore { uint base; int off; ubyte ty; uint val; uint blk; uint epoch; }
__gshared LastStore[4] lastStores;
__gshared uint lastStoreNext;

/// May a store of ssize bytes at sbase + soff write what `size` bytes at base + off hold?
bool mayAlias(uint base, long off, uint size, uint sbase, long soff, uint ssize)
{
    if (sbase != base)
    {
        const i = &ins[base], j = &ins[sbase];
        if (j.op == Op.frameaddr && j.c == 0x7FFF_FFFF) return i.op == Op.frameaddr && i.c == j.c;  // outgoing arguments
        if (i.op != Op.frameaddr || j.op != Op.frameaddr) return true;
        if (i.c != j.c) return false;       // two objects of the frame
        off += cast(int)i.a; soff += cast(int)j.a;
    }
    return off < soff + ssize && soff < off + size;
}

uint load(ubyte ty, Addr a)
{
    foreach (ref ls; lastStores)
        if (ls.blk == cur && ls.base == a.base && ls.off == a.off && ls.ty == ty) return ls.val;
    if (hcount > (1 << (HBITS - 1)))
        hashReset();
    // value number (load, base, off, epoch) within the block
    uint h = hashKey(Op.load, ty, a.base, B[cur].memEpoch + cur * 7919, cast(uint)a.off);
    for (;; h = (h + 1) & HMASK)
    {
        if (hstamp[h] != hgen) break;
        const w = htab[h];
        const i = &ins[w];
        if (i.op == Op.load && i.ty == ty && i.a == a.base && i.c == cast(uint)a.off && blockOf[w] == cur && i.b == B[cur].memEpoch)
            return w;
    }
    const v = emitRaw(Op.load, ty, a.base, B[cur].memEpoch, cast(uint)a.off, Fpinned);
    hstamp[h] = hgen; htab[h] = v; hcount++;
    return v;
}
__gshared Vec!uint storeEpoch;      // per instruction, as far as set: the memory epoch of its block after the store
__gshared bool kernNoStoreFwd;

void store(ubyte ty, Addr a, uint val)
{
    const s = emitRaw(Op.store, ty, a.base, val, cast(uint)a.off, Fpinned);
    B[cur].memEpoch++;
    // (room for the second half, should the variable stored to turn out to be two: promoteFrameObjects)
    if ((ty == Ty.f64 && !a64) || (ty == Ty.i64 && ins[a.base].op == Op.frameaddr)) emitRaw(Op.nop, Ty.none, 0, 0, 0);
    if (storeEpoch.n <= s) { const n0 = storeEpoch.n; storeEpoch.setLen(s + 1); foreach (k; n0 .. s) storeEpoch[k] = none; }
    storeEpoch[s] = B[cur].memEpoch;
    // the stores before it that it cannot have overwritten still forward their values
    foreach (ref ls; lastStores)
        if (ls.blk == cur && mayAlias(ls.base, ls.off, tyBytes(ls.ty), a.base, a.off, tyBytes(ty))) ls.blk = none;
    lastStores[lastStoreNext++ & 3] = LastStore(a.base, a.off, ty, val, cur, B[cur].memEpoch);
}
void clobberMemory() { B[cur].memEpoch++; foreach (ref ls; lastStores) ls.blk = none; }

// ---------------------------------------------------------------- control flow analysis

uint nsuccs(ref Blk b)
{
    final switch (b.term)
    {
        case Term.none: case Term.ret: case Term.retv: case Term.exit: return 0;
        case Term.jmp: return 1;
        case Term.br: return 2;
        case Term.sw: case Term.inv: return b.s1;
    }
}
uint succ(ref Blk b, uint k) { if (b.term == Term.sw || b.term == Term.inv) return swsucc[b.s0 + k]; return k ? b.s1 : b.s0; }

bool dominates(uint a, uint b)
{
    const ra = B[a].rpo;
    while (B[b].rpo > ra) b = B[b].idom;
    return a == b;
}

private bool onlyConstants(ref Blk b)
{
    if (b.phiHead != none) return false;
    foreach (v; b.first .. b.last)
    {
        const op = ins[v].op;
        if (op != Op.nop && op != Op.copy && !isVirtual(op)) return false;
    }
    return true;
}

private bool returnsValues(uint bi)
{
    auto b = &B[bi];
    if (b.term == Term.retv) return !(isConst(resolve(b.cond)) && (b.retHi == none || isConst(resolve(b.retHi))) && onlyConstants(*b));
    return b.term == Term.ret && !onlyConstants(*b);
}

/// The blocks that only return the same constant become one
void mergeReturns()
{
    uint[3][8] canon = void;
    uint ncanon = 0;
    foreach (bi; 0 .. B.n)
    {
        auto b = &B[bi];
        if (b.term != Term.retv || bi == entry || b.predHead == none || !onlyConstants(*b)) continue;
        const c = resolve(b.cond), h = b.retHi == none ? none : resolve(b.retHi);
        if (!isConst(c) || (h != none && !isConst(h))) continue;
        uint to = none;
        foreach (k; 0 .. ncanon) if (canon[k][0] == c && canon[k][1] == h) to = canon[k][2];
        if (to == none)
        {
            if (ncanon < canon.length) { canon[ncanon][0] = c; canon[ncanon][1] = h; canon[ncanon][2] = bi; ncanon++; }
            continue;
        }
        for (uint e = b.predHead; e != none; e = edges[e].next)
        {
            const p = edges[e].from;
            auto pb = &B[p];
            if (pb.term == Term.sw || pb.term == Term.inv)
            {
                foreach (k; 0 .. pb.s1) if (swsucc[pb.s0 + k] == bi) swsucc[pb.s0 + k] = to;
            }
            else
            {
                if (pb.s0 == bi) pb.s0 = to;
                if (pb.term == Term.br && pb.s1 == bi) pb.s1 = to;
            }
            addEdge(p, to);
        }
        b.predHead = none; b.npred = 0;
    }
}


/// DMD_KERN_PASSTIME: time spent in some functions called from several passes
__gshared bool subTimeOn;
__gshared ulong[8] subTicks; __gshared uint[8] subCalls;
struct SubTime
{
    uint k; ulong t0;
    this(uint k) nothrow @nogc { this.k = k; if (subTimeOn) { import core.time : MonoTime; t0 = MonoTime.currTime.ticks; } }
    ~this() nothrow @nogc { if (subTimeOn) { import core.time : MonoTime; subTicks[k] += MonoTime.currTime.ticks - t0; subCalls[k]++; } }
}

void analyzeCfg()
{
    auto st_ = SubTime(0);
    const nb = B.n;
    dfsState.setLen(nb); dfsIter.setLen(nb); loopEnd.setLen(nb); loopParent.setLen(nb); preheader.setLen(nb);
    foreach (i; 0 .. nb) { dfsState[i] = 0; B[i].reach = false; }
    // iterative depth-first search, postorder
    rpoList.setLen(nb);
    uint npost = 0;
    bool cyclic = false;
    dfsStack.n = 0; dfsStack.push(entry); dfsState[entry] = 1; dfsIter[entry] = 0;
    while (dfsStack.n)
    {
        const b = dfsStack[dfsStack.n - 1];
        const ns = nsuccs(B[b]);
        if (dfsIter[b] < ns)
        {
            uint k = kernThenFirst ? ns - 1 - dfsIter[b] : dfsIter[b];
            /* The successor visited last comes right behind the block. A block that returns goes there:
             * at the end of the function it would keep its values alive across everything in between.
             */
            if (ns == 2 && B[b].term == Term.br && !kernNoRetOrder)
            {
                // (one that only returns a constant keeps nothing alive, and is shared by all its uses)
                const r0 = returnsValues(B[b].s0), r1 = returnsValues(B[b].s1);
                if (r0 != r1) k = (r0 ? 1 : 0) ^ dfsIter[b];
            }
            dfsIter[b]++;
            const s = succ(B[b], k);
            if (!dfsState[s]) { dfsState[s] = 1; dfsIter[s] = 0; dfsStack.push(s); }
            else if (dfsState[s] == 1) cyclic = true;      // to a block still on the stack
        }
        else { dfsStack.n--; dfsState[b] = 2; rpoList[npost++] = b; }
    }
    foreach (i; 0 .. npost / 2) { const t = rpoList[i]; rpoList[i] = rpoList[npost - 1 - i]; rpoList[npost - 1 - i] = t; }
    rpoList.n = npost;
    foreach (i; 0 .. npost) { auto b = &B[rpoList[i]]; b.rpo = i; b.reach = true; b.idom = none; b.loop = none; }
    // dominators (Cooper, Harvey, Kennedy)
    B[entry].idom = entry;
    if (!cyclic)
    {   /* without a cycle every predecessor comes earlier in reverse postorder: one pass finds
         * the dominators, and there are no loops
         */
        irreducibleCfg = false;
        foreach (i; 1 .. npost)
        {
            const b = rpoList[i];
            uint nid = none;
            for (uint e = B[b].predHead; e != none; e = edges[e].next)
            {
                uint p = edges[e].from;
                if (!B[p].reach) continue;
                if (nid == none) { nid = p; continue; }
                uint q = nid;
                while (p != q)
                {
                    while (B[p].rpo > B[q].rpo) p = B[p].idom;
                    while (B[q].rpo > B[p].rpo) q = B[q].idom;
                }
                nid = p;
            }
            B[b].idom = nid;
        }
        foreach (i; 0 .. npost) { const h = rpoList[i]; loopEnd[h] = none; preheader[h] = none; loopParent[h] = none; }
        return;
    }
    bool changed = true;
    while (changed)
    {
        changed = false;
        foreach (i; 1 .. npost)
        {
            const b = rpoList[i];
            uint nid = none;
            for (uint e = B[b].predHead; e != none; e = edges[e].next)
            {
                uint p = edges[e].from;
                if (!B[p].reach || B[p].idom == none) continue;
                if (nid == none) { nid = p; continue; }
                uint q = nid;
                while (p != q)
                {
                    while (B[p].rpo > B[q].rpo) p = B[p].idom;
                    while (B[q].rpo > B[p].rpo) q = B[q].idom;
                }
                nid = p;
            }
            if (B[b].idom != nid) { B[b].idom = nid; changed = true; }
        }
    }
    // a cycle that is not a loop with a single entry?
    irreducibleCfg = false;
    foreach (i; 0 .. npost)
    {
        const b = rpoList[i];
        for (uint e = B[b].predHead; e != none; e = edges[e].next)
        {
            const p = edges[e].from;
            if (B[p].reach && B[p].rpo >= i && !dominates(b, p)) { irreducibleCfg = true; return; }
        }
    }
    /* Loops: a header is the target of an edge from a block it dominates, and the loop is the blocks
     * that reach such an edge without passing the header. Headers are visited outermost first,
     * so that B[].loop ends up as the innermost loop of each block.
     */
    loopItems.setLen(nb); itemNext.setLen(nb); itemTail.setLen(nb); loopMark.setLen(nb);
    memset(loopMark.p, 0xFF, nb * 4);
    bool anyLoop = false;
    foreach (i; 0 .. npost)
    {
        const h = rpoList[i];
        loopEnd[h] = none; preheader[h] = none; loopParent[h] = none;
        loopItems[h] = none; itemTail[h] = none;
        uint fwd = none, nfwd = 0;
        work.n = 0;
        for (uint e = B[h].predHead; e != none; e = edges[e].next)
        {
            const p = edges[e].from;
            if (!B[p].reach) continue;
            if (B[p].rpo >= i) work.push(p);
            else { fwd = p; nfwd++; }
        }
        if (!work.n) continue;
        anyLoop = true;
        loopEnd[h] = i;
        if (nfwd == 1 && B[fwd].term == Term.jmp) preheader[h] = fwd;
        loopParent[h] = B[h].loop;
        B[h].loop = h;
        loopMark[h] = h;                    // marks: in the loop of h
        while (work.n)
        {
            const b = work[--work.n];
            if (loopMark[b] == h) continue;
            loopMark[b] = h;
            B[b].loop = h;
            for (uint e = B[b].predHead; e != none; e = edges[e].next)
                if (B[edges[e].from].reach) work.push(edges[e].from);
        }
    }
    if (!anyLoop) return;
    /* Reorder so that each loop is contiguous: blocks that follow a loop's header in reverse
     * postorder without being in the loop move behind the loop. Each loop (and the function,
     * item list `nb`) gets the list of its blocks and inner loops, in reverse postorder.
     */
    uint rootHead = none, rootTail = none;
    foreach (i; 0 .. npost)
    {
        const b = rpoList[i];
        itemNext[b] = none;
        uint L = B[b].loop;
        if (L == b) L = loopParent[b];      // a header stands for its loop in the enclosing list
        if (L == none) { if (rootTail == none) rootHead = b; else itemNext[rootTail] = b; rootTail = b; }
        else { if (itemTail[L] == none) loopItems[L] = b; else itemNext[itemTail[L]] = b; itemTail[L] = b; }
    }
    // walk the lists depth first; dfsStack holds the loops that are open, dfsIter their positions
    uint n = 0;
    dfsStack.n = 0;
    uint it = rootHead;
    for (;;)
    {
        if (it == none)
        {
            if (!dfsStack.n) break;
            const L = dfsStack[--dfsStack.n];
            loopEnd[L] = n - 1;
            it = itemNext[L];
            continue;
        }
        rpoList[n] = it; B[it].rpo = n; n++;
        if (loopEnd[it] != none) { dfsStack.push(it); it = loopItems[it]; }
        else it = itemNext[it];
    }
    assert(n == npost);
    // which loops are left only from their headers?
    headerExitOnly.setLen(nb);
    foreach (i; 0 .. npost)
    {
        const b = rpoList[i];
        if (loopEnd[b] != none) headerExitOnly[b] = true;
        const ns = nsuccs(B[b]);
        for (uint L = B[b].loop; L != none; L = loopParent[L])
        {
            if (L == b) continue;
            foreach (k; 0 .. ns)
            {
                const sr = B[succ(B[b], k)].rpo;
                if (sr < B[L].rpo || sr > loopEnd[L]) { headerExitOnly[L] = false; break; }
            }
        }
    }
}

/// Is there a cycle that is not a loop with a single entry? Then the rpo ranges do not describe the liveness.
bool irreducible() { return irreducibleCfg; }

private bool definedOutside(uint v, uint header)
{
    if (isVirtual(ins[v].op)) return true;
    return B[blockOf[v]].rpo < B[header].rpo;
}

/// The known bytes (after their count as a uint) of the immutable variable whose address globaddr g is; null if not known
const(ubyte)* tableBytes(uint g)
{
    import core.atomic : atomicLoad;
    import dmd.backend.symbol : Symbol;
    const gi = &ins[g];
    if (gi.op != Op.globaddr) return null;
    auto s = cast(Symbol*)cast(size_t)(gi.b | (cast(ulong)gi.c << 32));
    const p = cast(const(ubyte)*)atomicLoad(*cast(shared(size_t)*)&s.Sconstdata);
    if (!p) return null;
    {   // with PIC on ELF a load from a global symbol's address reads its GOT entry (see elpicpie.el_picvar)
        import dmd.backend.cc : config; import dmd.backend.cdef : OBJ_ELF, CFG3pic, CFG3pie, SC;
        if (config.objfmt == OBJ_ELF && (config.flags3 & CFG3pic) &&
            (s.Sclass == SC.comdat || s.Sclass == SC.comdef || s.Sclass == SC.extern_ || (s.Sclass == SC.global && !(config.flags3 & CFG3pie))))
            return null;
    }
    return p;
}

/// The constant that load v reads from an immutable variable whose bytes the glue kept (Symbol.Sconstdata); none if not one
uint tableLoad(uint v)
{
    auto i = &ins[v];
    if (i.ty == Ty.v4 || i.ty == Ty.v2 || i.ty == Ty.none) return none;
    const p = tableBytes(i.a);
    if (!p) return none;
    const long off = cast(long)cast(int)ins[i.a].a + cast(long)cast(int)i.c;
    const n = tyBytes(i.ty);
    if (off < 0 || off + n > *cast(const(uint)*)p) return none;
    ulong bits = 0;
    foreach (k; 0 .. n) bits |= cast(ulong)p[cast(size_t)(uint.sizeof + off + k)] << (8 * k);
    return konst(i.ty, bits);
}

uint tyBytes(ubyte ty) { return ty == Ty.i8 ? 1 : ty == Ty.i16 ? 2 : (ty == Ty.i32 || ty == Ty.f32) ? 4 : 8; }

/// May the store k write what a load of `size` bytes at base + off reads?
private bool storeClobbers(uint k, uint base, int off, uint size)
{
    return overlap(base, off, size, resolve(ins[k].a), cast(int)ins[k].c, tyBytes(ins[k].ty));
}

/// Per frame object, from [1] on: 1 if its address is used for more than accessing it. [0]: so it may be for each of
/// them. Empty: not looked at yet
__gshared Vec!ubyte exposed;

/// As mayAlias, but also tells an object of the frame of which only accesses use the address from what a pointer leads to
bool overlap(uint base, long off, uint size, uint base2, long off2, uint size2) @nogc
{
    if (!mayAlias(base, off, size, base2, off2, size2)) return false;
    if (base == base2) return true;
    const r = rootOf(base), s = rootOf(base2);
    const rf = ins[r].op == Op.frameaddr, sf = ins[s].op == Op.frameaddr;
    if (rf && sf) return ins[r].c == ins[s].c;
    if (!rf && !sf) return true;
    return isExposed(ins[rf ? r : s].c);
}

private uint rootOf(uint v) @nogc
{
    v = resolve(v);
    while (ins[v].op == Op.add)
    {
        const a = resolve(ins[v].a), b = resolve(ins[v].b);
        if (ins[b].op == Op.frameaddr) return b;
        if (ins[b].op == Op.add && ins[a].op != Op.frameaddr && rootOf(b) != b && ins[rootOf(b)].op == Op.frameaddr) return rootOf(b);
        v = a;
    }
    return v;
}

/// Is the address of the frame object used for more than accessing it?
private bool isExposed(uint obj) @nogc
{
    if (exposed.n == 0)
    {
        void use(uint v)
        {
            v = resolve(v);
            foreach (n; 0 .. 8)
            {
                if (ins[v].op != Op.add) break;
                const b = resolve(ins[v].b);
                if (ins[b].op == Op.frameaddr) note(b);
                v = resolve(ins[v].a);
            }
            if (ins[v].op == Op.add) exposed[0] = 1;            // (too long a sum)
            note(v);
        }
        exposed.push(0);
        foreach (ri; 0 .. rpoList.n)
        {
            auto b = &B[rpoList[ri]];
            void one(uint v)
            {
                const i = &ins[v];
                switch (i.op)
                {
                    case Op.nop: case Op.copy: case Op.konst: case Op.param: case Op.ehreg: case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap:
                    case Op.add: case Op.load: case Op.memcpy: case Op.cmp: break;
                    case Op.store: use(i.b); break;
                    case Op.phi: foreach (k; 0 .. i.b) use(phiops[i.a + k]); break;
                    case Op.call:
                        for (uint k = 0; k < i.b; k += 2) use(args[i.a + k]);
                        if (!calls[i.c].sym) use(calls[i.c].target);
                        break;
                    case Op.sel: use(i.a); use(i.b); break;
                    default: use(i.a); if (hasB(i.op)) use(i.b); break;
                }
            }
            for (uint p = b.phiHead; p != none; p = phiNext[p]) one(p);
            for (uint h = b.hoistHead; h != none; h = hoistNext[h]) one(h);
            foreach (v; b.first .. b.last) if (ins[v].op != Op.phi) one(v);
            if (b.term == Term.retv) use(b.cond);
            if (b.term == Term.retv && b.retHi != none) use(b.retHi);
        }
    }
    return exposed[0] || (obj + 1 < exposed.n && exposed[obj + 1]);
}

private void note(uint v) @nogc
{
    if (ins[v].op != Op.frameaddr) return;
    const obj = ins[v].c;
    if (obj == outObj) return;
    if (obj == frameAnchor || obj >= frameObjs.n || frameObjs[obj].pinned) { exposed[0] = 1; return; }       // (it leads to all others)
    while (exposed.n < obj + 2) exposed.push(0);
    exposed[obj + 1] = 1;
}

private __gshared Vec!uint dirtyBefore;     // per rpo index: number of earlier blocks that write memory
private __gshared bool kernNoLoadCse, kernNoRefold;

/// Does the load v of block x read what the earlier load w of the same address read, or the earlier store w there wrote?
private bool loadAvailable(uint w, uint v, uint x)
{
    const i = &ins[v];
    Ins jj = ins[w];
    if (jj.op == Op.store)
    {
        if (w >= storeEpoch.n || storeEpoch[w] == none) return false;
        jj.b = storeEpoch[w];
    }
    const j = &jj;
    const base = i.a;
    const off = cast(int)i.c;
    const size = tyBytes(i.ty);
    uint budget = 256;
    // the instructions [from, to) of a block whose memory epoch advances by `epochs` over them
    bool clean(uint from, uint to, uint epochs)
    {
        if (epochs == 0) return true;
        if (to - from > budget) return false;
        budget -= to - from;
        uint stores = 0;
        foreach (k; from .. to)
        {
            const o = ins[k].op;
            if (o == Op.call || o == Op.memcpy) return false;
            if (o == Op.store) { if (storeClobbers(k, base, off, size)) return false; stores++; }
        }
        return stores == epochs;    // otherwise something else wrote memory (a volatile access)
    }
    const wb = blockOf[w];
    if (wb == x) return i.b >= j.b && clean(w + 1, v, i.b - j.b);
    if (!dominates(wb, x)) return false;
    if (!clean(w + 1, B[wb].last, B[wb].memEpoch - j.b)) return false;
    if (!clean(B[x].first, v, i.b)) return false;
    // the blocks between, and the loops around x that w is not in
    const rw = B[wb].rpo;
    uint hi = B[x].rpo;
    for (uint L = B[x].loop; L != none; L = loopParent[L])
    {
        if (rw >= B[L].rpo && rw <= loopEnd[L]) break;
        if (loopEnd[L] + 1 > hi) hi = loopEnd[L] + 1;
    }
    if (dirtyBefore[hi] == dirtyBefore[rw + 1]) return true;
    if (hi - rw > 64) return false;
    foreach (r; rw + 1 .. hi)
    {
        const b = rpoList[r];
        if (B[b].memEpoch && !clean(B[b].first, B[b].last, B[b].memEpoch)) return false;
    }
    return true;
}

/// Remove the edge from -> to, with the operands of the phis of `to` that come over it
void removeEdge(uint from, uint to)
{
    uint k = 0, prev = none;
    for (uint e = B[to].predHead; e != none; prev = e, e = edges[e].next, k++)
    {
        if (edges[e].from != from) continue;
        if (prev == none) B[to].predHead = edges[e].next; else edges[prev].next = edges[e].next;
        B[to].npred--;
        for (uint p = B[to].phiHead; p != none; p = phiNext[p])
        {
            auto i = &ins[p];
            if (i.op != Op.phi) continue;
            foreach (n; k .. i.b - 1) phiops[i.a + n] = phiops[i.a + n + 1];
            i.b--;
            if (i.b == 1 && resolve(phiops[i.a]) != p) { i.op = Op.copy; i.a = phiops[i.a]; }
        }
        return;
    }
}

/// Returns: 1 if integer comparisons d and c always have the same value, -1 if always the
/// opposite, 0 if that is not known
private int condRelation(uint d, uint c)
{
    auto i = &ins[d], j = &ins[c];
    if (i.op != Op.cmp || j.op != Op.cmp || i.ty != j.ty) return 0;
    return keyRelation(cmpKey(d), cmpKey(c));
}

private int keyRelation(CmpKey x, CmpKey y)
{
    if (x.a == y.b && x.b == y.a && !y.bConst) { y.a = x.a; y.b = x.b; y.c = condSwap(y.c); }
    if (x.a != y.a) return 0;
    if (x.bConst != y.bConst || (x.bConst ? x.k != y.k : x.b != y.b)) return 0;
    if (x.c == y.c) return 1;
    if (condNot(x.c) == y.c) return -1;
    return 0;
}

/// Returns: true if whoever comes to loop header h from its latch, for the k-th operands of the phis,
/// has taken a branch in the loop that decides the test of the header so that the loop goes on (on: by s0)
bool latchDecides(uint h, uint latch, uint k, bool on0)
{
    const c = resolve(B[h].cond);
    if (c == none || ins[c].op != Op.cmp) return false;
    const rel = edgeDecides(h, latch, k, c, true);
    return rel != 0 && (rel > 0) == on0;
}

/// Returns: 1 if the comparison c, of phis of loop header h and values from outside the loop, is true
/// for whoever comes to h from `from`, for the k-th operands of the phis, as a branch before has shown,
/// -1 if it is false, 0 if that is not known. inLoop: `from` is in the loop.
private int edgeDecides(uint h, uint from, uint k, uint c, bool inLoop)
{
    uint next(uint v)
    {
        if (v == none || isVirtual(ins[v].op)) return v;
        if (ins[v].op == Op.phi && blockOf[v] == h) return resolve(phiops[ins[v].a + k]);
        return blockOf[v] != h && dominates(blockOf[v], h) ? v : none;      // (another value each time around)
    }
    const ka = next(resolve(ins[c].a)), kb = next(resolve(ins[c].b));
    if (ka == none || kb == none) return 0;
    if (isConst(ka) && isConst(kb))
    {
        const r = thrCompare(ins[c].ty, cast(Cond)ins[c].c, constVal(ka), constVal(kb));
        return r ? 1 : -1;
    }
    return edgeShows(h, from, cmpKeyOf(ka, kb, cast(Cond)ins[c].c), ins[c].ty, inLoop ? h : none);
}

/// Returns: 1 if the comparison y is true for whoever goes from block `from` to block h, as a branch
/// before has shown, -1 if it is false, 0 if that is not known. Looks no further back than block `last`.
private int edgeShows(uint h, uint from, CmpKey y, ubyte ty, uint last)
{
    uint child = h;
    foreach (step; 0 .. 16)
    {
        const d = step == 0 ? from : B[child].idom;
        if (d == child && step || d == none) break;
        auto db = &B[d];
        if (db.term == Term.br && db.s0 != db.s1 && (step == 0 || B[child].npred == 1))
        {
            const dc = resolve(db.cond);
            if (dc != none && ins[dc].op == Op.cmp && ins[dc].ty == ty)
            {
                const rel = keyRelation(cmpKey(dc), y);
                if (rel && (child == db.s0 || child == db.s1)) return child == db.s0 ? rel : -rel;
            }
        }
        if (d == last) break;
        child = d;
    }
    return 0;
}

/// Returns: 1 if the comparison c, made in a block x of a loop, is true however the loop is entered and
/// gone around, -1 if it is always false, 0 if that is not known
private int loopDecides(uint x, uint c)
{
    if (ins[c].op != Op.cmp) return 0;
    const a = resolve(ins[c].a), b = resolve(ins[c].b);
    const p = ins[a].op == Op.phi ? a : b;
    if (ins[p].op != Op.phi) return 0;
    const h = blockOf[p];
    if (B[h].loop != h || !dominates(h, x)) return 0;
    int all = 0;
    uint k = 0;
    for (uint e = B[h].predHead; e != none; e = edges[e].next, k++)
    {
        const f = edges[e].from;
        if (!B[f].reach) return 0;
        const rel = edgeDecides(h, f, k, c, B[f].rpo >= B[h].rpo);
        if (rel == 0 || (all && rel != all)) return 0;
        all = rel;
    }
    return all;
}

/// Returns: 1 if the comparison c of a phi with a constant, or a value from before all of them, is true for all that the phi gets, over whatever
/// other phis, -1 if it is always false, 0 if that is not known
private int webDecides(uint c)
{
    if (ins[c].op != Op.cmp) return 0;
    uint p = resolve(ins[c].a), kc = resolve(ins[c].b);
    auto cond = cast(Cond)ins[c].c;
    if (isConst(p)) { const t = p; p = kc; kc = t; cond = condSwap(cond); }
    if (!isConst(kc) && ins[p].op == Op.phi && ins[kc].op == Op.phi) { if (const r = webDecides2(p, kc, cond, ins[c].ty)) return r; }
    if (!isConst(kc) && ins[kc].op == Op.phi) { const t = p; p = kc; kc = t; cond = condSwap(cond); }
    return webDecides2(p, kc, cond, ins[c].ty);
}

private int webDecides2(uint p, uint kc, Cond cond, ubyte ty)
{
    if (ins[p].op != Op.phi) return 0;
    const fixed = isConst(kc);
    if (!fixed && isVirtual(ins[kc].op)) return 0;
    uint[16] web = void;
    uint n = 1;
    web[0] = p;
    int all = 0;
    for (uint w = 0; w < n; w++)
    {
        const q = web[w], b = blockOf[q];
        if (!fixed && (blockOf[kc] == b || !dominates(blockOf[kc], b))) return 0;
        uint k = 0;
    edge:
        for (uint e = B[b].predHead; e != none; e = edges[e].next, k++)
        {
            const u = resolve(phiops[ins[q].a + k]);
            if (u == none) return 0;
            int rel = 0;
            if (u == kc) rel = thrCompare(ty, cond, 0, 0) ? 1 : -1;
            else if (isConst(u) && fixed) rel = thrCompare(ty, cond, constVal(u), constVal(kc)) ? 1 : -1;
            else if (isConst(u)) { rel = edgeShows(b, edges[e].from, cmpKeyOf(u, kc, cond), ty, none); if (!rel) return 0; }
            else
            {
                foreach (x; web[0 .. n]) if (x == u) continue edge;
                rel = edgeShows(b, edges[e].from, cmpKeyOf(u, kc, cond), ty, none);
                if (rel == 0)
                {
                    if (ins[u].op != Op.phi || n == web.length) return 0;
                    web[n++] = u;
                    continue;
                }
            }
            if (all && rel != all) return 0;
            all = rel;
        }
    }
    return all;
}

/// The values an integer can have, as a signed number
private struct Range
{
    long lo, hi;
nothrow @nogc:
    static Range all(ubyte ty)
    {
        return ty == Ty.i8 ? Range(byte.min, byte.max) : ty == Ty.i16 ? Range(short.min, short.max) :
               ty == Ty.i32 ? Range(int.min, int.max) : Range(long.min, long.max);
    }
    void meet(Range o) { if (o.lo > lo) lo = o.lo; if (o.hi < hi) hi = o.hi; }
    bool within(Range o) { return lo >= o.lo && hi <= o.hi; }
}

/// The constant v as a signed number of type ty (it may be of a wider type, of which only that much is used)
private long constAs(uint v, ubyte ty)
{
    const u = constVal(v);
    return ty == Ty.i8 ? cast(byte)u : ty == Ty.i16 ? cast(short)u : ty == Ty.i32 ? cast(int)u : cast(long)u;
}

/// What branches taken by all that come from block `from` to block h (none: that are in `from`) show about v,
/// from comparisons with constants
private Range shownRange(uint v, uint h, uint from, int depth = 0)
{
    auto r = Range.all(ins[v].ty);
    uint child = h == none ? from : h;
    foreach (step; 0 .. 8)
    {
        const d = step == 0 && h != none ? from : B[child].idom;
        if (d == none || (d == child && (step || h == none))) break;
        auto db = &B[d];
        if (db.term == Term.br && db.s0 != db.s1 && (child == db.s0 || child == db.s1) && ((step == 0 && h != none) || B[child].npred == 1))
        {
            const dc = resolve(db.cond);
            if (dc != none && ins[dc].op == Op.cmp && ins[dc].ty == ins[v].ty)
            {
                uint a = resolve(ins[dc].a), b = resolve(ins[dc].b);
                auto c = cast(Cond)ins[dc].c;
                if (isConst(a)) { const t = a; a = b; b = t; c = condSwap(c); }
                if (b == v && a != v) { b = a; a = v; c = condSwap(c); }
                if (a == v && !isConst(b))
                {   // less than something: not the largest number; more than what is not negative: positive
                    if (child == db.s1) c = condNot(c);
                    const w = Range.all(ins[v].ty);
                    if (c == Cond.lt) r.meet(Range(w.lo, w.hi - 1));
                    else if (c == Cond.gt || c == Cond.ge)
                    {
                        const lo = depth < 4 ? rangeOf(b, ins[v].ty, child, depth + 2).lo : w.lo;
                        r.meet(Range(c == Cond.gt && lo < w.hi ? lo + 1 : lo, w.hi));
                    }
                }
                else if (a == v)
                {
                    if (child == db.s1) c = condNot(c);
                    const k = constAs(b, ins[v].ty);
                    switch (c)
                    {
                        case Cond.eq: r.meet(Range(k, k)); break;
                        case Cond.lt: if (k != long.min) r.meet(Range(long.min, k - 1)); break;
                        case Cond.le: r.meet(Range(long.min, k)); break;
                        case Cond.gt: if (k != long.max) r.meet(Range(k + 1, long.max)); break;
                        case Cond.ge: r.meet(Range(k, long.max)); break;
                        case Cond.ult: if (k > 0) r.meet(Range(0, k - 1)); break;
                        case Cond.ule: if (k >= 0) r.meet(Range(0, k)); break;
                        default: break;
                    }
                }
            }
        }
        child = d;
    }
    return r;
}

/// Does the operation that makes v tell something about its values (see rangeOf)?
private bool tellsRange(uint v)
{
    switch (ins[v].op)
    {
        case Op.zext: case Op.sext: case Op.add: return true;
        case Op.and: case Op.shr: return isConst(resolve(ins[v].b));
        case Op.phi: return ins[v].b == 2 && B[blockOf[v]].loop == blockOf[v];
        default: return false;
    }
}

/// The values v, used as a number of type ty, can have in block x
private Range rangeOf(uint v, ubyte ty, uint x, int depth)
{
    v = resolve(v);
    auto i = &ins[v];
    auto r = Range.all(i.ty);
    if (isConst(v)) return Range(constAs(v, ty), constAs(v, ty));
    if (i.ty != ty) return Range.all(ty);
    if (depth > 5 || isFloat(ty)) return r;
    switch (i.op)
    {
        case Op.zext: case Op.sext:
        {
            const from = i.c == 8 ? Ty.i8 : i.c == 16 ? Ty.i16 : i.c == 32 ? Ty.i32 : Ty.i64;
            if (from == Ty.i64) break;
            const w = Range.all(cast(ubyte)from);
            auto a = rangeOf(i.a, cast(ubyte)from, x, depth + 1);
            if (i.op == Op.sext || a.lo >= 0) r.meet(a);
            else r.meet(Range(0, 2 * w.hi + 1));
            break;
        }
        case Op.and:
        {
            const b = resolve(i.b);
            if (isConst(b) && constAs(b, ty) >= 0) r = Range(0, constAs(b, ty));
            break;
        }
        case Op.shr:
        {
            const b = resolve(i.b);
            if (!isConst(b)) break;
            const n = constVal(b), bits = 8 * tyBytes(i.ty);
            if (n > 0 && n < bits) r = Range(0, cast(long)((bits == 64 ? ulong.max : (1UL << bits) - 1) >> n));
            break;
        }
        case Op.add:
        {
            const b = resolve(i.b);
            if (!isConst(b) || (i.ty != Ty.i32 && i.ty != Ty.i64)) break;
            const k = constAs(b, ty);
            const a = rangeOf(i.a, ty, x, depth + 1), w = r;
            if (k >= 0 ? a.hi <= w.hi - k : a.lo >= w.lo - k)
                r = Range(k < 0 || a.lo <= long.max - k ? a.lo + k : w.lo, k >= 0 || a.hi >= long.min - k ? a.hi + k : w.hi);
            break;
        }
        case Op.phi:
        {   // a loop counter that goes up: from what it starts with, as long as it does not wrap around
            const h = blockOf[v];
            if (i.b != 2 || B[h].loop != h) break;
            uint start = none, inc = none, k = 0;
            Range up = Range(long.min, long.min);
            const at = i.a;
            for (uint e = B[h].predHead; e != none; e = edges[e].next, k++)
            {
                const u = resolve(phiops[at + k]), f = edges[e].from;
                if (!B[f].reach) return r;
                if (!isConst(u) && ins[u].ty != ty) return r;
                auto w = isConst(u) ? Range.all(ty) : shownRange(u, h, f, depth);
                if (B[f].rpo >= B[h].rpo) inc = u;
                else { start = u; w.meet(rangeOf(u, ty, f, depth + 1)); up.lo = w.lo; }
                if (w.hi > up.hi) up.hi = w.hi;
            }
            if (start == none || inc == none || ins[inc].op != Op.add || ins[inc].ty != ty || resolve(ins[inc].a) != v || !isConst(resolve(ins[inc].b))) break;
            const step = constAs(resolve(ins[inc].b), ty);
            const all = r;
            r.meet(shownRange(v, none, blockOf[inc], depth));      // (tested before it is counted up)
            if (step <= 0 || (up.hi > all.hi - step && r.hi > all.hi - step)) { r = all; break; }
            r = Range(up.lo, up.hi);
            break;
        }
        default: break;
    }
    r.meet(shownRange(v, none, x, depth));
    return r;
}

/// Returns: 1 if the comparison c, made in block x, is true for all values its operands can have, -1 if it is
/// false for all, 0 if that is not known
private int rangeDecides(uint x, uint c)
{
    if (ins[c].op != Op.cmp) return 0;
    const ty = ins[c].ty;
    if (ty != Ty.i32 && ty != Ty.i64) return 0;
    const a = rangeOf(ins[c].a, ty, x, 0);
    if (a == Range.all(ty)) return 0;
    const b = rangeOf(ins[c].b, ty, x, 0);
    auto cond = cast(Cond)ins[c].c;
    if (a.lo >= 0 && b.lo >= 0)
        cond = cond == Cond.ult ? Cond.lt : cond == Cond.ule ? Cond.le : cond == Cond.ugt ? Cond.gt : cond == Cond.uge ? Cond.ge : cond;
    static int less(Range p, Range q) { return p.hi < q.lo ? 1 : p.lo >= q.hi ? -1 : 0; }
    switch (cond)
    {
        case Cond.lt: return less(a, b);
        case Cond.ge: return -less(a, b);
        case Cond.gt: return less(b, a);
        case Cond.le: return -less(b, a);
        case Cond.ne: return a.hi < b.lo || b.hi < a.lo ? 1 : 0;
        case Cond.eq: return a.hi < b.lo || b.hi < a.lo ? -1 : 0;
        default: return 0;
    }
}

private __gshared Vec!uint knownAt;     // per instruction: the block that branches on it, or none (useKnownConds); see useIndexRanges

/// Call f with where each operand of the instructions of block b is, and the block it has to be available in
private void operandsOf(uint b, scope void delegate(ref uint, uint) nothrow @nogc f)
{
    auto blk = &B[b];
    for (uint p = blk.phiHead; p != none; p = phiNext[p])
    {
        if (ins[p].op != Op.phi) continue;
        uint k = 0;
        for (uint e = blk.predHead; e != none && k < ins[p].b; e = edges[e].next, k++) f(phiops[ins[p].a + k], edges[e].from);
    }
    void one(uint v)
    {
        const op = ins[v].op;
        if (op <= Op.globaddr || op == Op.tlsaddr || op == Op.trap || op == Op.callhi) return;
        if (op == Op.call)
        {
            const a = ins[v].a, n = ins[v].b, c = ins[v].c;
            for (uint k = 0; k < n; k += 2) f(args[a + k], b);
            if (!calls[c].sym) f(calls[c].target, b);
            return;
        }
        f(ins[v].a, b);
        if (hasB(op)) f(ins[v].b, b);
        if (op == Op.sel) f(ins[v].c, b);
    }
    foreach (v; blk.first .. blk.last) if (blockOf[v] == b && !(ins[v].fl & Fhoisted)) one(v);
    for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) one(h);
    if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
    {
        f(blk.cond, b);
        if (blk.retHi != none) f(blk.retHi, b);
    }
}

/// What is comparison c, that knownAt[c] branches on, for whoever goes from block f to block h? -1 if that is not known
private int condOver(uint c, uint f, uint h)
{
    if (c >= knownAt.n || knownAt[c] == none) return -1;
    const d = knownAt[c], s0 = B[d].s0, s1 = B[d].s1;
    if (f == d) return h == s0 ? 1 : 0;
    if (B[s0].npred == 1 && dominates(s0, f)) return 1;
    if (B[s1].npred == 1 && dominates(s1, f)) return 0;
    return -1;
}

/* A comparison is 1 where its branch was taken and 0 where it was not: phis that bring it from there get the
 * constant, for the jump threading. Returns whether there was one.
 */
bool useKnownConds()
{
    bool any = false, found = false;
    foreach (ri; 0 .. rpoList.n)
    {
        const d = rpoList[ri];
        if (B[d].term != Term.br || B[d].s0 == B[d].s1) continue;
        const c = resolve(B[d].cond);
        if (ins[c].op != Op.cmp && ins[c].op != Op.fcmp) continue;
        if (!any)
        {
            any = true;
            knownAt.setLen(ins.n);
            memset(knownAt.p, 0xFF, ins.n * uint.sizeof);
        }
        if (knownAt[c] == none) knownAt[c] = d;
    }
    if (!any) return false;
    foreach (ri; 0 .. rpoList.n)
    {
        const h = rpoList[ri];
        for (uint p = B[h].phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            uint k = 0;
            for (uint e = B[h].predHead; e != none && k < ins[p].b; e = edges[e].next, k++)
            {
                const r = condOver(resolve(phiops[ins[p].a + k]), edges[e].from, h);
                if (r < 0) continue;
                const n = konst(Ty.i32, r);
                phiops[ins[p].a + k] = n;
                found = true;
            }
        }
        // a block that branches on it again, where that is known from where one comes: on a phi of the constants
        auto hb = &B[h];
        if (hb.term != Term.br || hb.s0 == hb.s1 || hb.loop == h || h == entry || hb.hoistHead != none) continue;
        const c = resolve(hb.cond);
        uint j = h;                 // where the ways come together: the block, or the one before
        if (hb.npred == 1)
        {
            j = edges[hb.predHead].from;
            if (B[j].term != Term.jmp || B[j].loop == j || j == entry || B[j].hoistHead != none) continue;
        }
        auto jb = &B[j];
        if (jb.npred < 2) continue;
        if (c >= knownAt.n || knownAt[c] == none || knownAt[c] == h) continue;
        bool all = true;
        for (uint e = jb.predHead; e != none && all; e = edges[e].next) all = B[edges[e].from].reach && condOver(c, edges[e].from, j) >= 0;
        foreach (v; hb.first .. hb.last) if (ins[v].op > Op.globaddr && !thrPure(ins[v].op)) all = false;
        if (j != h) foreach (v; jb.first .. jb.last) if (ins[v].op > Op.globaddr && !thrPure(ins[v].op)) all = false;
        if (!all) continue;
        const k1 = konst(Ty.i32, 1), k0 = konst(Ty.i32, 0);
        const first = phiops.n;
        uint n = 0;
        for (uint e = jb.predHead; e != none; e = edges[e].next, n++) phiops.push(condOver(c, edges[e].from, j) ? k1 : k0);
        const save = cur;
        cur = j;
        const q = emitRaw(Op.phi, Ty.i32, first, n, 0);
        cur = save;
        phiNext.setLen(ins.n);
        phiNext[q] = jb.phiHead; jb.phiHead = q;
        hb.cond = q;
        found = true;
    }
    return found;
}

/// Is the upper half of the register with the 32 bit value v clear?
private bool upperClear(uint v, int depth = 0)
{
    v = resolve(v);
    if (ins[v].op != Op.phi && ins[v].op != Op.sel) return regMax(v) <= uint.max;
    if (ins[v].ty != Ty.i32 || depth > 3) return false;
    if (knownAt[v] == 1) return true;       // (seen: as far as the others go)
    knownAt[v] = 1;
    bool ok = true;
    if (ins[v].op == Op.sel) ok = upperClear(ins[v].a, depth + 1) && upperClear(ins[v].b, depth + 1);
    else foreach (k; 0 .. ins[v].b) if (!upperClear(phiops[ins[v].a + k], depth + 1)) { ok = false; break; }
    knownAt[v] = none;
    return ok;
}

/* 32 bit numbers used with 64: comparisons that need no more than the 32 bits are made with them, and a number that
 * is not negative wherever it is used needs no sign extension. Late, as the vectoriser knows the loops
 * from before. Returns whether anything changed: uses are to be counted again.
 */
bool useIndexRanges()
{
    bool any = false, changed = false;
    foreach (v; 0 .. ins.n)
        if (ins[v].op == Op.sext && ins[v].c == 32 && (ins[v].fl & Flive) && ins[v].ty == Ty.i64) { any = true; break; }
    if (!any) return false;
    bool wide(uint v) { return ins[v].op == Op.sext && ins[v].c == 32 && ins[v].ty == Ty.i64; }
    foreach (v; 0 .. ins.n)
    {
        auto i = &ins[v];
        if (i.op != Op.cmp || i.ty != Ty.i64 || !(i.fl & Flive) || !wide(i.a)) continue;
        if (wide(i.b)) i.b = resolve(ins[i.b].a);
        else if (isConst(i.b) && constVal(i.b) <= int.max) { const k = konst(Ty.i32, constVal(i.b)); i = &ins[v]; i.b = k; }
        else continue;
        i.a = resolve(ins[i.a].a);
        i.ty = Ty.i32;
        changed = true;
    }
    // 0: not looked at, 1: seen by upperClear, 2: no negative numbers so far, 3: to be extended
    knownAt.setLen(ins.n);
    memset(knownAt.p, 0xFF, ins.n * uint.sizeof);
    any = false;
    foreach (ri; 0 .. rpoList.n)
        operandsOf(rpoList[ri], (ref uint u, uint b)
        {
            if (u >= knownAt.n || !wide(u) || knownAt[u] == 3) return;
            const a = resolve(ins[u].a);
            if (knownAt[u] == none && !upperClear(a)) { knownAt[u] = 3; return; }
            const ok = ins[a].ty == Ty.i32 && rangeOf(a, Ty.i32, b, 0).lo >= 0;
            knownAt[u] = ok ? 2 : 3;
            if (ok) any = true;
        });
    if (any) foreach (v; 0 .. knownAt.n)
        if (knownAt[v] == 2 && wide(v)) { ins[v].op = Op.copy; ins[v].a = resolve(ins[v].a); changed = true; }
    if (changed) resolveAll();
    return changed;
}

private bool thrCompare(ubyte ty, Cond c, ulong a, ulong b)
{
    static ulong mask(ubyte ty, ulong u) { return ty == Ty.i8 ? u & 0xFF : ty == Ty.i16 ? u & 0xFFFF : ty == Ty.i32 ? u & 0xFFFF_FFFF : u; }
    static long sext(ubyte ty, ulong u)
    {
        switch (ty) { case Ty.i8: return cast(byte)u; case Ty.i16: return cast(short)u; case Ty.i32: return cast(int)u; default: return cast(long)u; }
    }
    a = mask(ty, a); b = mask(ty, b);
    const sa = sext(ty, a), sb = sext(ty, b);
    final switch (c)
    {
        case Cond.eq: return a == b; case Cond.ne: return a != b;
        case Cond.lt: return sa < sb; case Cond.le: return sa <= sb;
        case Cond.gt: return sa > sb; case Cond.ge: return sa >= sb;
        case Cond.ult: return a < b; case Cond.ule: return a <= b;
        case Cond.ugt: return a > b; case Cond.uge: return a >= b;
    }
}

private struct CmpKey { uint a, b; Cond c; bool bConst; long k; }

/// A comparison with a constant on the right; unsigned tests against 0 and 1 that are
/// really (in)equality with 0 become that
private CmpKey cmpKey(uint v)
{
    return cmpKeyOf(resolve(ins[v].a), resolve(ins[v].b), cast(Cond)ins[v].c);
}

private CmpKey cmpKeyOf(uint a, uint b, Cond c)
{
    CmpKey r;
    r.a = a; r.b = b; r.c = c;
    if (isConst(r.a) && !isConst(r.b)) { const t = r.a; r.a = r.b; r.b = t; r.c = condSwap(r.c); }
    if (isConst(r.b))
    {
        r.bConst = true; r.k = constVal(r.b);
        if (r.k == 1 && (r.c == Cond.ult || r.c == Cond.uge)) { r.k = 0; r.c = r.c == Cond.ult ? Cond.eq : Cond.ne; }
        else if (r.k == 0 && (r.c == Cond.ule || r.c == Cond.ugt)) r.c = r.c == Cond.ule ? Cond.eq : Cond.ne;
    }
    return r;
}

/// A branch on a constant, or on a condition that a dominating branch has decided, becomes a jump.
/// Returns whether there was one: the control flow graph then has to be analyzed again.
bool foldBranches()
{
    bool any = false;
    foreach (ri; 0 .. rpoList.n)
    {
        const x = rpoList[ri];
        auto blk = &B[x];
        if (blk.term != Term.br || blk.s0 == blk.s1) continue;
        // a branch on a comparison widened to an integer: on the comparison
        {
            uint w = resolve(blk.cond);
            foreach (n; 0 .. 4)
            {
                if (ins[w].op != Op.zext && ins[w].op != Op.sext) break;
                w = resolve(ins[w].a);
            }
            if (w != resolve(blk.cond) && (ins[w].op == Op.cmp || ins[w].op == Op.fcmp)) blk.cond = w;
        }
        const c = blk.cond;
        int known = -1;
        if (isConst(c)) known = constVal(c) != 0;
        else if ((known = thrEval(x, resolve(c), none, 0)) < 0)
        {
            // is there a hint at the values of what is compared? (its own operation, or a branch before on the same)
            const ci = &ins[resolve(c)];
            const isCmp = ci.op == Op.cmp;
            const ca = isCmp ? resolve(ci.a) : none, cb = isCmp ? resolve(ci.b) : none;
            bool hint = isCmp && (tellsRange(ca) || tellsRange(cb));
            uint child = x;
            foreach (step; 0 .. 16)
            {
                const d = B[child].idom;
                if (d == child || d == none) break;
                auto db = &B[d];
                if (db.term == Term.br && db.s0 != db.s1 && B[child].npred == 1)
                {
                    const dc = resolve(db.cond);
                    const rel = db.cond == c ? 1 : condRelation(dc, c);
                    if (isCmp && !hint && ins[dc].op == Op.cmp)
                    {
                        const da = resolve(ins[dc].a), dd = resolve(ins[dc].b);
                        hint = isConst(dd) ? da == ca || da == cb : isConst(da) && (dd == ca || dd == cb);
                    }
                    if (rel != 0)
                    {
                        if (child == db.s0) { known = rel > 0; break; }
                        if (child == db.s1) { known = rel < 0; break; }
                    }
                }
                child = d;
            }
            if (known < 0)
            {
                int rel = loopDecides(x, resolve(c));
                if (rel == 0) rel = webDecides(resolve(c));
                if (rel == 0 && hint) rel = rangeDecides(x, resolve(c));
                if (rel) known = rel > 0;
            }
        }
        if (known < 0) continue;
        const dead = known ? blk.s1 : blk.s0;
        if (!known) blk.s0 = blk.s1;
        blk.term = Term.jmp;
        removeEdge(x, dead);
        any = true;
    }
    threadedLast = !kernNoThread && threadBranches();
    if (threadedLast) any = true;
    return any;
}

private __gshared
{
    Vec!uint thrOwner;      // per instruction: the block it belongs to (phi or condition) if that may be jumped over, or none
    Vec!uint thrCands;      // blocks that branch on what their phis bring
    Vec!ubyte thrBad;       // per block: a value of it is used where jumping over it would break dominance
    Vec!uint thrNext;       // per block: the candidate it jumps to (a block passing values on), or itself for a candidate
    Vec!uint thrVals;
    Vec!uint thrPlan;       // predecessor, block jumped over, target, first of the operands in thrVals
    Vec!uint thrOwned;      // the blocks whose values are marked in thrOwner
}
__gshared bool kernNoThread;
__gshared bool threadedLast;            // did the last foldBranches() make jumps over blocks?

/* Evaluate the condition v of block y, made of zext/sext/cmp/and/or/xor with constants of phi
 * p, for p = k. Returns: 0, 1, or -1 if it cannot be done.
 */
private int thrEval(uint y, uint v, uint p, ulong k)
{
    static ulong mask(ubyte ty, ulong u) { return ty == Ty.i8 ? u & 0xFF : ty == Ty.i16 ? u & 0xFFFF : ty == Ty.i32 ? u & 0xFFFF_FFFF : u; }
    static long sext(ubyte ty, ulong u)
    {
        switch (ty) { case Ty.i8: return cast(byte)u; case Ty.i16: return cast(short)u; case Ty.i32: return cast(int)u; default: return cast(long)u; }
    }
    // (or in the block before, if that is the only one)
    const x = B[y].npred == 1 ? edges[B[y].predHead].from : none;
    bool val(uint w, out ulong r, int d)
    {
        if (d > 6) return false;
        if (w == p) { r = mask(ins[p].ty, k); return true; }
        if (isConst(w)) { r = constVal(w); return true; }
        auto i = &ins[w];
        if (p != none && (w < B[y].first || w >= B[y].last) && (x == none || w < B[x].first || w >= B[x].last)) return false;
        switch (i.op)
        {
            case Op.zext: case Op.sext:
            {
                ulong a;
                if (!val(resolve(i.a), a, d + 1)) return false;
                const bits = i.c;
                if (bits < 64)
                {
                    a &= (1UL << bits) - 1;
                    if (i.op == Op.sext && (a >> (bits - 1)) & 1) a |= ~((1UL << bits) - 1);
                }
                r = mask(i.ty, a);
                return true;
            }
            case Op.and: case Op.or: case Op.xor:
            {
                ulong a, b;
                if (!val(resolve(i.a), a, d + 1) || !val(resolve(i.b), b, d + 1)) return false;
                r = mask(i.ty, i.op == Op.and ? a & b : i.op == Op.or ? a | b : a ^ b);
                return true;
            }
            case Op.cmp:
            {
                ulong a, b;
                if (!val(resolve(i.a), a, d + 1) || !val(resolve(i.b), b, d + 1)) return false;
                r = thrCompare(i.ty, cast(Cond)i.c, a, b);
                return true;
            }
            default:
                return false;
        }
    }
    ulong r;
    if (!val(v, r, 0)) return -1;
    return mask(ins[v].ty, r) != 0;
}

private bool thrPure(Op op)
{
    return op == Op.cmp || op == Op.zext || op == Op.sext || op == Op.and || op == Op.or || op == Op.xor;
}

/// Does block x have only phis, copies and what may compute a condition, and nothing that the threading must keep?
private bool thrPassBlock(uint x)
{
    auto blk = &B[x];
    if (blk.loop == x || x == entry || blk.hoistHead != none || blk.ghost != none || blk.term != Term.jmp)
        return false;
    foreach (v; blk.first .. blk.last)
        if (ins[v].op > Op.globaddr && !thrPure(ins[v].op)) return false;
    return true;
}

/* Jump threading: a block y that only branches on a value computed from one of its phis, where
 * that phi has a constant from predecessor P, is jumped over: P goes on to the successor that
 * the constant selects. Also through a block x before y that only passes values on, when the
 * constant comes into x. (Blocks that turn a test into 0 or 1 and test that again.)
 * Returns whether there was one: the control flow graph then has to be analyzed again.
 */
private bool threadBranches()
{
    thrCands.n = 0;
    {
        const old = thrOwner.n;
        thrOwner.setLen(ins.n);
        if (ins.n > old) memset(thrOwner.p + old, 0xFF, (ins.n - old) * uint.sizeof);
    }
    thrNext.setLen(B.n);
    thrBad.setLen(B.n);
    foreach (ri; 0 .. rpoList.n)
    {
        const y = rpoList[ri];
        auto blk = &B[y];
        if (blk.term != Term.br || blk.s0 == blk.s1 || blk.loop == y || y == entry || blk.hoistHead != none ||
            blk.ghost != none)
            continue;
        // everything in the block computes the condition
        bool ok = true;
        foreach (v; blk.first .. blk.last)
        {
            const op = ins[v].op;
            if (op <= Op.globaddr) continue;
            if (!thrPure(op))
            {
                ok = false;
                break;
            }
        }
        if (!ok) continue;
        thrCands.push(y);
    }
    if (!thrCands.n) return false;
    thrOwned.n = 0;
    void own(uint x, uint y)
    {
        thrOwned.push(x);
        thrNext[x] = y;
        thrBad[x] = 0;
        for (uint p = B[x].phiHead; p != none; p = phiNext[p]) thrOwner[p] = x;
        foreach (v; B[x].first .. B[x].last) if (ins[v].op > Op.globaddr) thrOwner[v] = x;
    }
    foreach (n; 0 .. thrCands.n)
    {
        const y = thrCands[n];
        own(y, y);
        for (uint e = B[y].predHead; e != none; e = edges[e].next)
        {
            const x = edges[e].from;
            if (x != y && thrPassBlock(x) && B[x].phiHead != none && thrOwner[B[x].phiHead] == none &&
                (B[x].s0 == y))
                own(x, y);
        }
    }
    // uses of those values elsewhere than in the condition and the phis over the edges going on
    void use(uint u, uint at)
    {
        u = resolve(u);
        if (u >= thrOwner.n) return;
        const o = thrOwner[u];
        if (o != none && o != at && thrNext[o] != at) thrBad[o] = 1;
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        auto blk = &B[b];
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            uint k = 0;
            for (uint e = blk.predHead; e != none; e = edges[e].next, k++)
            {
                if (k >= ins[p].b) break;
                const u = resolve(phiops[ins[p].a + k]);
                if (u >= thrOwner.n) continue;
                const o = thrOwner[u];
                if (o == none) continue;
                const from = edges[e].from, y = thrNext[o];
                // over an edge leaving the block: to the candidate it passes values to, or on from a candidate
                if (from == o && y != o && b == y) continue;
                if (from == y && b != y && b != o && (b == B[y].s0 || b == B[y].s1)) continue;
                thrBad[o] = 1;
            }
        }
        void uses(uint v)
        {
            auto i = &ins[v];
            const op = i.op;
            if (op <= Op.globaddr || op == Op.tlsaddr || op == Op.trap || op == Op.callhi) return;
            if (op == Op.call)
            {
                for (uint k = 0; k < i.b; k += 2) use(args[i.a + k], b);
                auto ci = &calls[i.c];
                if (!ci.sym) use(ci.target, b);
                return;
            }
            use(i.a, b);
            if (hasB(op)) use(i.b, b);
            if (op == Op.sel) use(i.c, b);
        }
        foreach (v; blk.first .. blk.last) uses(v);
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) uses(h);
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            use(blk.cond, b);
            if (blk.retHi != none) use(blk.retHi, b);
        }
    }
    bool any = false;
    foreach (n; 0 .. thrCands.n)
    {
        const y = thrCands[n];
        if (thrBad[y]) continue;
        const c = resolve(B[y].cond);
        // the phi the condition depends on: of y, or of its only predecessor if that passes values on
        uint p = none;
        for (uint q = B[y].phiHead; q != none; q = phiNext[q])
            if (ins[q].op == Op.phi && thrEval(y, c, q, 0) >= 0) { p = q; break; }
        if (p == none && B[y].npred == 1)
        {
            const x = edges[B[y].predHead].from;
            if (thrOwner.n > B[x].phiHead && B[x].phiHead != none && thrOwner[B[x].phiHead] == x && thrNext[x] == y && !thrBad[x])
                for (uint q = B[x].phiHead; q != none; q = phiNext[q])
                    if (ins[q].op == Op.phi && thrEval(y, c, q, 0) >= 0) { p = q; break; }
        }
        if (p == none) continue;
        thrVals.n = 0;
        thrPlan.n = 0;
        /* the value of `w` coming over the edge into the target from y, for the path
         * pb -> (x ->) y where pb is edge kx of x and x is edge ky of y
         */
        bool mapVal(ref uint w, uint x, uint kx, uint ky)
        {
            w = resolve(w);
            if (w >= thrOwner.n || thrOwner[w] == none) return true;
            if (thrOwner[w] == y)
            {
                if (ins[w].op != Op.phi) return false;
                w = resolve(phiops[ins[w].a + ky]);
                if (w >= thrOwner.n || thrOwner[w] == none) return true;
            }
            if (x != none && thrOwner[w] == x && ins[w].op == Op.phi)
            {
                w = resolve(phiops[ins[w].a + kx]);
                return true;
            }
            return false;
        }
        void plan(uint pb, uint via, uint t, uint x, uint kx, uint ky)
        {
            auto pred = &B[pb];
            if (pred.term != Term.jmp && !(pred.term == Term.br && pred.s0 != pred.s1)) return;
            if (t == y || t == via || (pred.term == Term.br && (pred.s0 == t || pred.s1 == t))) return;
            for (uint m = 0; m < thrPlan.n; m += 4)
                if (thrPlan[m] == pb && thrPlan[m + 1] == via) return;
            // the operands of the phis of t for the new edge
            uint kt = 0, ke;
            for (ke = B[t].predHead; ke != none; ke = edges[ke].next, kt++)
                if (edges[ke].from == y) break;
            if (ke == none) return;
            const v0 = thrVals.n;
            for (uint q = B[t].phiHead; q != none; q = phiNext[q])
            {
                if (ins[q].op != Op.phi) { thrVals.push(none); continue; }
                uint w = phiops[ins[q].a + kt];
                if (!mapVal(w, x, kx, ky)) { thrVals.n = v0; return; }
                thrVals.push(w);
            }
            thrPlan.push(pb); thrPlan.push(via); thrPlan.push(t); thrPlan.push(v0);
        }
        const pInY = thrOwner[p] == y;
        uint ky = 0;
        for (uint e = B[y].predHead; e != none; e = edges[e].next, ky++)
        {
            const f = edges[e].from;
            uint u = pInY ? resolve(phiops[ins[p].a + ky]) : p;
            if (isConst(u))
            {
                const r = thrEval(y, c, p, constVal(u));
                if (r >= 0) plan(f, y, r ? B[y].s0 : B[y].s1, none, 0, ky);
                continue;
            }
            // through a block that passes values on
            if (u >= thrOwner.n || thrOwner[u] != f || ins[u].op != Op.phi || thrNext[f] != y || thrBad[f]) continue;
            uint kx = 0;
            for (uint e2 = B[f].predHead; e2 != none; e2 = edges[e2].next, kx++)
            {
                const u2 = resolve(phiops[ins[u].a + kx]);
                if (!isConst(u2)) continue;
                const r = thrEval(y, c, p, constVal(u2));
                if (r >= 0) plan(edges[e2].from, f, r ? B[y].s0 : B[y].s1, f, kx, ky);
            }
        }
        for (uint m = 0; m < thrPlan.n; m += 4)
        {
            const pb = thrPlan[m], via = thrPlan[m + 1], t = thrPlan[m + 2], v0 = thrPlan[m + 3];
            auto pred = &B[pb];
            // pb -> t instead of pb -> via
            if (pred.s0 == via) pred.s0 = t;
            else pred.s1 = t;
            removeEdge(pb, via);
            addEdge(pb, t);     // (the first edge now: each phi gets its operand in front)
            uint j = v0;
            for (uint q = B[t].phiHead; q != none; q = phiNext[q], j++)
            {
                if (ins[q].op != Op.phi) continue;
                const first = phiops.n, cnt = ins[q].b, old = ins[q].a;
                phiops.push(thrVals[j]);
                foreach (mm; 0 .. cnt) phiops.push(phiops[old + mm]);
                ins[q].a = first; ins[q].b = cnt + 1;
            }
            any = true;
        }
    }
    // clear the marks
    foreach (n; 0 .. thrOwned.n)
    {
        const x = thrOwned[n];
        for (uint p = B[x].phiHead; p != none; p = phiNext[p]) if (p < thrOwner.n) thrOwner[p] = none;
        foreach (v; B[x].first .. B[x].last) if (v < thrOwner.n) thrOwner[v] = none;
    }
    return any;
}

/// Phis left with one distinct operand: removing a trivial phi during construction does not look again at
/// the phis that use it, so a variable that a loop does not change keeps a header phi fed by a merge phi
void cleanPhis()
{
    auto st_ = SubTime(1);
    // values do not arrive from blocks that cannot be reached (call after analyzeCfg)
    foreach (bi; 0 .. B.n)
    {
        if (dfsState[bi] || bi == entry) continue;
        foreach (k; 0 .. nsuccs(B[bi])) removeEdge(bi, succ(B[bi], k));
        B[bi].term = Term.exit;
    }
    bool again = true;
    while (again)
    {
        again = false;
        foreach (bi; 0 .. B.n)
            for (uint p = B[bi].phiHead; p != none; p = phiNext[p])
            {
                if (ins[p].op != Op.phi || ins[p].b == 0) continue;
                uint same = none;
                bool many = false;
                foreach (k; 0 .. ins[p].b)
                {
                    const op = resolve(phiops[ins[p].a + k]);
                    if (op == same || op == p) continue;
                    if (same != none) { many = true; break; }
                    same = op;
                }
                if (many || same == none) continue;
                ins[p].op = Op.copy; ins[p].a = same;
                again = true;
            }
    }
}

/// The same for the instructions that were moved to the end of a block
void resolveHoisted(ref Blk blk)
{
    for (uint h = blk.hoistHead; h != none; h = hoistNext[h])
    {
        auto i = &ins[h];
        const op = i.op;
        if (op <= Op.globaddr || op == Op.tlsaddr || op == Op.trap || op == Op.callhi || op == Op.call) continue;
        i.a = resolve(i.a);
        if (hasB(op)) i.b = resolve(i.b);
        if (op == Op.sel) i.c = resolve(i.c);
    }
}

/// Replace the operands that are copies by what they are copies of
void resolveAll()
{
    auto st_ = SubTime(2);
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            foreach (k; 0 .. ins[p].b) phiops[ins[p].a + k] = resolve(phiops[ins[p].a + k]);
        }
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            const op = i.op;
            if (op <= Op.globaddr || op == Op.tlsaddr || op == Op.trap || op == Op.callhi) continue;
            if (op == Op.call)
            {
                for (uint k = 0; k < i.b; k += 2) args[i.a + k] = resolve(args[i.a + k]);
                auto ci = &calls[i.c];
                if (!ci.sym) ci.target = resolve(ci.target);
                continue;
            }
            i.a = resolve(i.a);
            if (hasB(op)) i.b = resolve(i.b);
            if (op == Op.sel) i.c = resolve(i.c);
        }
        // (what if-conversion moved here)
        resolveHoisted(*blk);
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            blk.cond = resolve(blk.cond);
            if (blk.retHi != none) blk.retHi = resolve(blk.retHi);
        }
    }
}

__gshared bool haveFloorConv;   // the target converts to an integer rounding toward minus infinity (f2i, c & 2)

/* The truncation of x to an integer fixed up to round toward minus infinity,
 *      t = f2i x; f = i2f t; sel (f > x) ? t - 1 : t
 * (or x < f, or the negation of either with the operands the other way around) is one
 * conversion rounding that way: the same for every x the integer can hold, and for NaN.
 */
private void fuseFloor(uint p)
{
    auto i = &ins[p];
    uint x, isf;
    if (!floorOf(i.ty, i.a, i.b, i.c, x, isf)) return;
    i.op = Op.f2i; i.a = x; i.b = 0; i.c = isf | 2;
}

/// Is c ? vt : vf, of type ty, such a fixed up truncation? Of x then, with isf as Op.f2i has it in c
private bool floorOf(ubyte ty, uint vt, uint vf, uint c, out uint xr, out uint isf)
{
    auto ci = &ins[resolve(c)];
    if (ci.op != Op.fcmp || (ty != Ty.i32 && ty != Ty.i64)) return false;
    uint f, x;
    switch (ci.c & 15)
    {
        case Cond.gt: f = resolve(ci.a); x = resolve(ci.b); break;
        case Cond.lt: x = resolve(ci.a); f = resolve(ci.b); break;
        default: return false;
    }
    const neg = (ci.c & condNeg) != 0;
    const sv = resolve(neg ? vf : vt), tv = resolve(neg ? vt : vf);
    auto t = &ins[tv];
    if (t.op != Op.f2i || t.ty != ty || (t.c & 2) || resolve(t.a) != x) return false;
    auto fi = &ins[f];
    if (fi.op != Op.i2f || resolve(fi.a) != tv || fi.c != (ty == Ty.i64 ? 64 : 32) ||
        fi.ty != ins[x].ty || (t.c & 1) != (fi.ty == Ty.f32)) return false;
    auto si = &ins[sv];
    if (si.ty != ty || resolve(si.a) != tv || !isConst(resolve(si.b))) return false;
    const k = sconstVal(resolve(si.b), ty);
    if (!(si.op == Op.sub && k == 1) && !(si.op == Op.add && k == -1)) return false;
    xr = x; isf = t.c & 1;
    return true;
}

__gshared bool haveSel;         // the target has a conditional select for integers
__gshared bool haveSelF;        // and for floating point

/* If-conversion: a branch around one or two short blocks without side effects that only decides
 * which values go on becomes selects. Returns whether there was one.
 */
private __gshared Vec!uint ifcDropped;     // blocks if-conversion left: their instructions moved to the branch
private __gshared bool ifcShared;           // it copied a block for one of its predecessors, which changes more
private __gshared Vec!uint keepRpo;

/* After if-conversion: the analysis of the control flow graph without the arms that were left, as
 * analyzeCfg would make it. An arm only jumps on, to the join or along its chain, and is reached
 * only from the branch, so none is a loop header, a preheader or the dominator of a block that
 * stays, and the order of the other blocks does not change. DMD_KERN_CFGCHECK=1 compares.
 */
void ifConvertedCfg()
{
    if (ifcShared) { ifcShared = false; analyzeCfg(); cleanPhis(); return; }
    foreach (a; ifcDropped[]) { B[a].reach = false; dfsState[a] = 0; }
    ifcDropped.n = 0;
    const n0 = rpoList.n;
    keepRpo.setLen(n0 + 1);
    uint n = 0;
    foreach (i; 0 .. n0)
    {
        keepRpo[i] = n;     // blocks that stay before old index i
        const b = rpoList[i];
        if (!B[b].reach) continue;
        B[b].rpo = n; rpoList[n++] = b;
    }
    keepRpo[n0] = n;
    rpoList.n = n;
    foreach (i; 0 .. n)
    {
        const h = rpoList[i];
        if (loopEnd[h] != none) loopEnd[h] = keepRpo[loopEnd[h] + 1] - 1;
    }
    if (cfgCheck) checkCfg();
}

private __gshared int cfgCheckOn = -1;
private bool cfgCheck()
{
    if (cfgCheckOn < 0) { import core.stdc.stdlib : getenv; cfgCheckOn = getenv("DMD_KERN_CFGCHECK") !is null; }
    return cfgCheckOn != 0;
}

private void checkCfg()
{
    import core.stdc.stdio : fprintf, stderr;
    import dmd.backend.cc : funcsym_p;
    import dmd.backend.mem : mem_malloc, mem_free;
    const n = rpoList.n, nb = B.n;
    auto r = cast(uint*)mem_malloc(n * 4);
    auto info = cast(uint*)mem_malloc(nb * 6 * 4);
    auto hx = cast(bool*)mem_malloc(nb);
    foreach (i; 0 .. n) r[i] = rpoList[i];
    foreach (b; 0 .. nb)
    {
        const reached = B[b].reach;
        info[b * 6 + 0] = reached; info[b * 6 + 1] = reached ? B[b].idom : 0; info[b * 6 + 2] = reached ? B[b].loop : 0;
        const hdr = reached && loopEnd[b] != none;
        info[b * 6 + 3] = reached ? loopEnd[b] : 0; info[b * 6 + 4] = hdr ? preheader[b] : 0; info[b * 6 + 5] = hdr ? loopParent[b] : 0;
        hx[b] = hdr && headerExitOnly[b];
    }
    analyzeCfg();
    bool bad = rpoList.n != n;
    foreach (i; 0 .. n) if (!bad && rpoList[i] != r[i]) bad = true;
    foreach (b; 0 .. nb)
    {
        const reached = B[b].reach;
        const hdr = reached && loopEnd[b] != none;
        if (info[b * 6 + 0] != reached || info[b * 6 + 1] != (reached ? B[b].idom : 0) || info[b * 6 + 2] != (reached ? B[b].loop : 0) ||
            info[b * 6 + 3] != (reached ? loopEnd[b] : 0) || info[b * 6 + 4] != (hdr ? preheader[b] : 0) ||
            info[b * 6 + 5] != (hdr ? loopParent[b] : 0) || hx[b] != (hdr && headerExitOnly[b]))
        { bad = true; fprintf(stderr, "CFGCHECK B%u differs\n", b); }
    }
    if (bad) fprintf(stderr, "CFGCHECK mismatch in %s\n", funcsym_p.Sident.ptr);
    mem_free(r); mem_free(info); mem_free(hx);
}

/* The phis that decide where the load is whose value a switch in a loop goes by: the program counter
 * of an interpreter. As a select it would make the next load wait for the comparison, and with it
 * everything after; the processor predicts a branch. (A binary search, where a select is right, has no switch)
 */
private __gshared Vec!uint steering;
private void findSteering()
{
    steering.n = 0;
    void from(uint v, int depth)
    {
        v = resolve(v);
        auto i = &ins[v];
        if (depth > 12) return;
        switch (i.op)
        {
            case Op.add: case Op.sub: from(i.a, depth + 1); from(i.b, depth + 1); break;
            case Op.shl: case Op.sext: case Op.zext: from(i.a, depth + 1); break;
            case Op.phi:
                foreach (p; steering[]) if (p == v) return;
                if (steering.n == 32) return;
                steering.push(v);
                foreach (k; 0 .. i.b) from(phiops[ins[v].a + k], depth + 1);
                break;
            default: break;
        }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        auto b = &B[rpoList[ri]];
        if (b.term != Term.sw || b.loop == none) continue;
        uint v = resolve(b.cond);
        foreach (step; 0 .. 6)
        {
            const op = ins[v].op;
            if (op == Op.load) { from(ins[v].a, 0); break; }
            if (op != Op.and && op != Op.shr && op != Op.zext && op != Op.sext && op != Op.sub && op != Op.add) break;
            v = resolve(ins[v].a);
        }
    }
}
private bool steers(uint p) { foreach (q; steering[]) if (p == q) return true; return false; }

bool ifConvert()
{
    if (!haveSel && !haveFloorConv) return false;       // (without a select, only for the conversions that round down)
    ifcDropped.n = 0;
    bool any = false;
    // an arm: a chain of blocks reached only from x that jump on and hold at most `max` cheap instructions.
    // Gives the last block of the chain, or none.
    // (a join an earlier if-conversion made keeps its list of phis, now selects)
    bool hasPhi(uint b)
    {
        for (uint p = B[b].phiHead; p != none; p = phiNext[p]) if (ins[p].op == Op.phi) return true;
        return false;
    }
    uint arm(uint a, uint x, uint max)
    {
        uint n = 0;
        for (uint steps = 0; ; steps++)
        {
            auto b = &B[a];
            if (b.term != Term.jmp || b.npred != 1 || hasPhi(a) || (b.hoistHead != none && !haveSel) || a == x || steps > 3) return none;
            // (what an earlier if-conversion put at the end of the block: selects and what they need)
            for (uint h = b.hoistHead; h != none; h = hoistNext[h])
            {
                const op = ins[h].op;
                if (op == Op.nop || op == Op.copy || isVirtual(op)) continue;
                const hok = op == Op.sel || op == Op.cmp || (haveSelF && (op == Op.fcmp || op == Op.fneg || op == Op.fabs || op == Op.fadd || op == Op.fsub || op == Op.fmul)) ||
                    (op >= Op.add && op <= Op.zext && op != Op.mul && op != Op.umulh && op != Op.smulh && op != Op.bsf && op != Op.bsr);
                if (!hok || ++n > max) return none;
            }
            foreach (v; b.first .. b.last)
            {
                auto i = &ins[v];
                const op = i.op;
                if (op == Op.nop || op == Op.copy || isVirtual(op)) continue;
                if (blockOf[v] != a || (i.fl & Fhoisted)) continue;     // moved out by the loop pass
                // (and with selects of floating point values, the cheap float operations: an absolute value, a difference)
                const fok = op == Op.sel || (haveSelF && (op == Op.fneg || op == Op.fabs || op == Op.fadd || op == Op.fsub || op == Op.fmul || op == Op.fcmp));
                if (!fok && (!(op >= Op.add && op <= Op.cmp) || op == Op.mul || op == Op.umulh || op == Op.smulh || op == Op.bsf || op == Op.bsr)) return none;
                if (++n > max) return none;
            }
            const nx = b.s0;
            if (B[nx].npred != 1 || B[nx].term != Term.jmp || hasPhi(nx)) return a;
            a = nx;
        }
    }
    void moveTo(uint a, uint last, uint x)
    {
        for (;; a = B[a].s0)
        {
            auto b = &B[a];
            foreach (v; b.first .. b.last)
            {
                auto i = &ins[v];
                if (i.op == Op.nop || i.op == Op.copy || isVirtual(i.op) || blockOf[v] != a || (i.fl & Fhoisted)) continue;
                i.fl |= Fhoisted; blockOf[v] = x; hoistNext[v] = none;
                if (B[x].hoistTail == none) B[x].hoistHead = v; else hoistNext[B[x].hoistTail] = v;
                B[x].hoistTail = v;
            }
            for (uint h = b.hoistHead; h != none; )
            {
                const nx = hoistNext[h];
                blockOf[h] = x; hoistNext[h] = none;
                if (B[x].hoistTail == none) B[x].hoistHead = h; else hoistNext[B[x].hoistTail] = h;
                B[x].hoistTail = h;
                h = nx;
            }
            b = &B[a];
            b.hoistHead = b.hoistTail = none;
            if (a == last) break;
        }
    }
    /* The arm s of the branch in x is also reached from elsewhere: x gets its own copy of the one or
     * two instructions there. The other way goes to o, which is the join or an arm that ends in eo.
     */
    bool copyArm(uint x, uint s, uint o, uint eo)
    {
        auto sb = &B[s];
        const j = sb.s0;
        if (sb.term != Term.jmp || sb.npred < 2 || s == entry || s == x || sb.hoistHead != none || sb.ghost != none || j == s || j == x) return false;
        const po = o == j ? x : eo;
        if (o != j && B[eo].s0 != j) return false;
        uint[2] orig = none, copy = none;
        uint n = 0;
        foreach (v; sb.first .. sb.last)
        {
            const op = ins[v].op;
            if (op == Op.nop || op == Op.copy || isVirtual(op)) continue;
            if (blockOf[v] != s || (ins[v].fl & Fhoisted)) continue;
            if (!(op >= Op.add && op <= Op.cmp) || op == Op.mul || op == Op.umulh || op == Op.smulh || op == Op.bsf || op == Op.bsr || n == 2) return false;
            orig[n++] = v;
        }
        // the places of the edges x to s, s to j and po to j
        static uint edgeOf(uint from, uint to, out uint k)
        {
            for (uint e = B[to].predHead; e != none; e = edges[e].next, k++) if (edges[e].from == from) return e;
            return none;
        }
        uint kx, ks, ko;
        if (edgeOf(x, s, kx) == none || edgeOf(s, j, ks) == none) return false;
        const eoj = edgeOf(po, j, ko);
        if (eoj == none) return false;
        uint nphi = 0;
        bool anyPhi = false;
        for (uint p = B[j].phiHead; p != none; p = phiNext[p])
        {
            auto i = &ins[p];
            if (i.op != Op.phi) continue;
            // the same either way, or a select
            const w = resolve(phiops[i.a + ks]);
            bool made = false;
            foreach (q; 0 .. n) if (orig[q] == w) made = true;
            anyPhi = true;
            if (!made && sameValue(ins[w].op == Op.phi && blockOf[w] == s ? resolve(phiops[ins[w].a + kx]) : w, resolve(phiops[i.a + ko]))) continue;
            if ((isFloat(i.ty) && !haveSelF) || i.ty == Ty.i8 || i.ty == Ty.i16 || steers(p) || ++nphi > 2) return false;
        }
        if (sb.loop == s)
        {   // a loop around the join, of which this is the way back: what s defines may be used all over the loop.
            // Now that there is a way to the join around s, the join needs phis for that
            uint[2] outer = none;
            uint nouter = 0;
            bool many = false;
            bool ofS(uint v)
            {
                if (ins[v].op == Op.phi) return blockOf[v] == s;
                foreach (k; 0 .. n) if (orig[k] == v) return true;
                return false;
            }
            foreach (rj; sb.rpo .. rpoList.n)
                operandsOf(rpoList[rj], (ref uint u, uint at)
                {
                    const v = resolve(u);
                    if (at == s || !ofS(v)) return;
                    foreach (k; 0 .. nouter) if (outer[k] == v) return;
                    if (nouter == 2) many = true; else outer[nouter++] = v;
                });
            if (many || nphi + nouter > 2) return false;
            foreach (d; outer[0 .. nouter])
                if ((isFloat(ins[d].ty) && !haveSelF) || ins[d].ty == Ty.i8 || ins[d].ty == Ty.i16) return false;
            const save = cur;
            cur = j;
            foreach (d; outer[0 .. nouter])
            {
                const first = phiops.n, ty = ins[d].ty;
                const p = emitRaw(Op.phi, ty, first, B[j].npred, 0);
                foreach (k; 0 .. B[j].npred) phiops.push(k == ks ? d : p);
                foreach (rj; sb.rpo .. rpoList.n)
                    operandsOf(rpoList[rj], (ref uint u, uint at) { if (at != s && resolve(u) == d) u = p; });
                phiNext.setLen(ins.n);
                phiNext[p] = B[j].phiHead; B[j].phiHead = p;
                nphi++;
            }
            hoistNext.setLen(ins.n);
            cur = save;
        }
        if (!nphi && !anyPhi) return false;
        uint map(uint v)
        {
            v = resolve(v);
            foreach (k; 0 .. n) if (orig[k] == v) return copy[k];
            if (ins[v].op == Op.phi && blockOf[v] == s) return resolve(phiops[ins[v].a + kx]);
            return v;
        }
        if (o != j) moveTo(o, eo, x);
        const save = cur, c = B[x].cond;
        cur = x;
        const n0 = ins.n;
        foreach (k; 0 .. n)
        {
            const i = ins[orig[k]];
            copy[k] = emitRaw(i.op, i.ty, map(i.a), hasB(i.op) ? map(i.b) : i.b, i.c);
        }
        const onTrue = B[x].s0 == s;
        for (uint p = B[j].phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            const vs = map(phiops[ins[p].a + ks]), vo = resolve(phiops[ins[p].a + ko]);
            const w = sameValue(vs, vo) ? vo : emitRaw(Op.sel, ins[p].ty, onTrue ? vs : vo, onTrue ? vo : vs, c);
            phiops[ins[p].a + ko] = w;
        }
        appendHoisted(n0, x);
        cur = save;
        edges[eoj].from = x;
        removeEdge(x, s);
        if (o != j) removeEdge(x, o);
        B[x].term = Term.jmp; B[x].s0 = j;
        return true;
    }
    hoistNext.setLen(ins.n);
    findSteering();
    foreach_reverse (ri; 0 .. rpoList.n)
    {
        const x = rpoList[ri];
        auto xb = &B[x];
        if (xb.term != Term.br || xb.s0 == xb.s1) continue;
        const t = xb.s0, f = xb.s1;
        const et = arm(t, x, 2), ef = arm(f, x, 2);
        uint j, pt, pf;         // the join and its predecessors on the true and the false path
        if (et != none && B[et].s0 == f) { j = f; pt = et; pf = x; }
        else if (ef != none && B[ef].s0 == t) { j = t; pt = x; pf = ef; }
        else if (et != none && ef != none && B[et].s0 == B[ef].s0) { j = B[et].s0; pt = et; pf = ef; }
        else
        {
            if (haveSel && ((ef != none || f == B[t].s0) && copyArm(x, t, f, ef) || (et != none || t == B[f].s0) && copyArm(x, f, t, et))) any = ifcShared = true;
            continue;
        }
        auto jb = &B[j];
        if (jb.npred != 2 || j == x || jb.phiHead == none) continue;
        // which operand of the phis comes over which path
        uint kt = none, kf = none, k = 0;
        for (uint e = jb.predHead; e != none; e = edges[e].next, k++)
        {
            if (edges[e].from == pt && kt == none) kt = k;
            else if (edges[e].from == pf) kf = k;
        }
        if (kt == none || kf == none) continue;
        uint nphi = 0;
        bool ok = true;
        for (uint p = jb.phiHead; p != none; p = phiNext[p])
        {
            auto i = &ins[p];
            if (i.op != Op.phi) continue;
            if (i.b != 2 || (isFloat(i.ty) && !haveSelF) || i.ty == Ty.i8 || i.ty == Ty.i16 || steers(p)) ok = false;
            nphi++;
        }
        if (!ok || nphi == 0 || nphi > 2) continue;
        const c = xb.cond;
        if (!haveSel)
        {
            uint p = jb.phiHead, x_, isf_;
            while (ins[p].op != Op.phi) p = phiNext[p];
            if (nphi != 1 || !floorOf(ins[p].ty, phiops[ins[p].a + kt], phiops[ins[p].a + kf], c, x_, isf_)) continue;
        }
        if (pt != x) moveTo(t, pt, x);
        if (pf != x) moveTo(f, pf, x);
        for (uint p = jb.phiHead; p != none; p = phiNext[p])
        {
            auto i = &ins[p];
            if (i.op != Op.phi) continue;
            const vt = phiops[i.a + kt], vf = phiops[i.a + kf];
            if (sameValue(vt, vf)) { i.op = Op.copy; i.a = resolve(vt); continue; }   // (the same either way)
            i.op = Op.sel; i.a = vt; i.b = vf; i.c = c;
            if (haveFloorConv) fuseFloor(p);
            i.fl |= Fhoisted; blockOf[p] = x; hoistNext[p] = none;
            if (xb.hoistTail == none) xb.hoistHead = p; else hoistNext[xb.hoistTail] = p;
            xb.hoistTail = p;
        }
        // the arms are left
        if (pt != x) for (uint a = t; ; a = B[a].s0) { ifcDropped.push(a); if (a == pt) break; }
        if (pf != x) for (uint a = f; ; a = B[a].s0) { ifcDropped.push(a); if (a == pf) break; }
        // x now jumps to the join
        if (pt != x) { removeEdge(x, t); removeEdge(pt, j); }
        if (pf != x) { removeEdge(x, f); removeEdge(pf, j); }
        if (pt != x && pf != x) addEdge(x, j);
        xb.term = Term.jmp; xb.s0 = j;
        any = true;
    }
    return any;
}

/* Is the value val, stored with type ty, what a load of that type there gives? A load of less than
 * a register leaves the rest of the register clear, and its users count on that (see ext)
 */
bool storedAsLoaded(uint val, ubyte ty, int depth = 0)
{
    const j = &ins[val];
    if (isFloat(ty)) return j.ty == ty;
    if (isFloat(j.ty) && j.op != Op.fcmp) return false;
    if (ty == Ty.i64) return true;
    if (j.op == Op.load) return j.ty == ty;
    if (ty != Ty.i32 || j.ty != Ty.i32) return false;
    switch (j.op)
    {
        // made by instructions that write 32 bits, which clears the upper half
        case Op.add: case Op.sub: case Op.mul: case Op.and: case Op.or: case Op.xor: case Op.shl: case Op.shr: case Op.sar:
        case Op.neg: case Op.not_: case Op.zext: case Op.sext: case Op.cmp: case Op.fcmp:
            return true;
        case Op.konst:
            return (constVal(val) >> 32) == 0;
        case Op.sel:        // (all of the register is selected)
            return depth < 4 && storedAsLoaded(resolve(j.a), ty, depth + 1) && storedAsLoaded(resolve(j.b), ty, depth + 1);
        default:
            return false;
    }
}

/// Put the instructions made since there were n0 of them at the end of block b (as those moved out of loops are)
void appendHoisted(uint n0, uint b)
{
    hoistNext.setLen(ins.n + 64);
    foreach (v; n0 .. ins.n)
    {
        if (isVirtual(ins[v].op)) continue;
        ins[v].fl |= Fhoisted; blockOf[v] = b; hoistNext[v] = none;
        if (B[b].hoistTail == none) B[b].hoistHead = v; else hoistNext[B[b].hoistTail] = v;
        B[b].hoistTail = v;
    }
}

__gshared bool kernNoIv;

/* Strength reduction: where a loop counts i up by a constant and uses i * C + x, with x from before
 * the loop, as an address (C a constant that is not a scale of an addressing mode, or any value from
 * before the loop), that address becomes a
 * variable of the loop that is counted up by itself: p = i0 * C + x before the loop, p += C * step
 * where i is counted. Call before gvnLicm, on loops as analyzeCfg found them.
 */
void reduceStrength()
{
    if (kernNoIv) return;
    struct Mul { uint v; ulong c; uint m; }        // times the constant c, or if there is one the value m
    struct Made { uint m, x, p; }
    Mul[8] muls = void;
    Made[8] made = void;
    foreach (ri; 0 .. rpoList.n)
    {
        const h = rpoList[ri];
        auto hb = &B[h];
        if (hb.loop != h || preheader[h] == none || hb.npred != 2) continue;
        const pre = preheader[h];
        // which operand of the header's phis comes from before the loop
        const kEntry = edges[hb.predHead].from == pre ? 0 : 1;
        uint nphi = 0;
        for (uint ph = hb.phiHead; ph != none; ph = phiNext[ph])
        {
            if (ins[ph].op != Op.phi || ins[ph].ty != Ty.i64 || ins[ph].b != 2) continue;
            if (++nphi > 8) break;
            const i0 = resolve(phiops[ins[ph].a + kEntry]), inc = resolve(phiops[ins[ph].a + 1 - kEntry]);
            if (inc == none || ins[inc].op != Op.add || resolve(ins[inc].a) != ph || !isConst(resolve(ins[inc].b))) continue;
            if (ins[inc].fl & Fhoisted) continue;
            const incBlk = blockOf[inc];
            const step = constVal(resolve(ins[inc].b));
            uint nmul = 0, nmade = 0;
            foreach (rj; ri .. loopEnd[h] + 1)
            {
                const b = rpoList[rj];
                auto blk = &B[b];
                foreach (v; blk.first .. blk.last)
                {
                    auto i = &ins[v];
                    if (blockOf[v] != b || i.ty != Ty.i64) continue;
                    if ((i.op == Op.mul || i.op == Op.shl) && resolve(i.a) == ph && isConst(resolve(i.b)))
                    {
                        const y = constVal(resolve(i.b));
                        if (i.op == Op.shl ? (y > 3 && y < 32) : (y & (y - 1)) != 0)
                        {
                            if (nmul < muls.length) muls[nmul++] = Mul(v, i.op == Op.shl ? 1UL << y : y, none);
                        }
                        continue;
                    }
                    if (i.op == Op.mul && nmul < muls.length)
                    {
                        const m = resolve(i.a) == ph ? resolve(i.b) : resolve(i.b) == ph ? resolve(i.a) : none;
                        if (m != none && !isConst(m) && definedOutside(m, h)) { muls[nmul++] = Mul(v, 0, m); continue; }
                    }
                    if (i.op != Op.add || !nmul) continue;
                    const a = resolve(i.a), bb = resolve(i.b);
                    uint k = none, x;
                    foreach (q; 0 .. nmul)
                    {
                        if (muls[q].v == a) { k = q; x = bb; break; }
                        if (muls[q].v == bb) { k = q; x = a; break; }
                    }
                    if (k == none || x == none || !definedOutside(x, h)) continue;
                    uint p = none;
                    foreach (q; 0 .. nmade) if (made[q].m == muls[k].v && made[q].x == x) p = made[q].p;
                    if (p == none)
                    {
                        if (nmade == made.length) continue;
                        const c = muls[k].c, m = muls[k].m;
                        const saveCur = cur;
                        // its value on entry, made before the loop
                        cur = pre;
                        uint n0 = ins.n;
                        const e0 = binop(Op.add, Ty.i64, binop(Op.mul, Ty.i64, i0, m == none ? konst(Ty.i64, c) : m), x);
                        const by = m == none ? konst(Ty.i64, c * step) : binop(Op.mul, Ty.i64, m, konst(Ty.i64, step));
                        appendHoisted(n0, pre);
                        // the phi, and its value the next time round, made where i is counted
                        cur = h;
                        const first = phiops.n;
                        phiops.push(none); phiops.push(none);
                        p = emitRaw(Op.phi, Ty.i64, first, 2, 0);
                        phiNext.setLen(ins.n);
                        phiNext[p] = B[h].phiHead; B[h].phiHead = p;
                        cur = incBlk;
                        n0 = ins.n;
                        const pn = emitRaw(Op.add, Ty.i64, p, by, 0);
                        appendHoisted(n0, incBlk);
                        phiops[first + kEntry] = e0;
                        phiops[first + 1 - kEntry] = pn;
                        cur = saveCur;
                        made[nmade++] = Made(muls[k].v, x, p);
                    }
                    ins[v].op = Op.copy; ins[v].a = p;
                }
            }
        }
    }
}

private __gshared Vec!uint alwaysRun;       // per block: the loop (header) that runs it each time round before anything else can leave, or none
private __gshared Vec!ubyte loopWrites;     // per loop header: 0 not looked at, 2 has a call or the like
__gshared bool kernNoLoadHoist;

/// Does nothing in the loop L write what a load of `size` bytes at base + off reads?
private bool loopKeeps(uint L, uint base, int off, uint size)
{
    if (loopWrites[L] == 2) return false;
    uint budget = 1024;
    foreach (ri; B[L].rpo .. loopEnd[L] + 1)
    {
        const b = rpoList[ri];
        auto blk = &B[b];
        if (!blk.memEpoch || blk.term == Term.exit) continue;       // (a failed check does not go on)
        if (blk.last - blk.first > budget) return false;
        budget -= blk.last - blk.first;
        uint stores = 0;
        foreach (k; blk.first .. blk.last)
        {
            const o = ins[k].op;
            if (o == Op.call || o == Op.memcpy || o == Op.tlsaddr) { loopWrites[L] = 2; return false; }
            if (o == Op.store) { if (storeClobbers(k, base, off, size)) return false; stores++; }
        }
        if (stores != blk.memEpoch) { loopWrites[L] = 2; return false; }     // a volatile access
    }
    return true;
}

/// One forward pass in reverse postorder: operands are resolved, pure instructions are value numbered
/// against the dominator tree, and loop-invariant ones move to the preheader of the outermost loop they are invariant in.
/// So does a load that a loop makes each time round, of what the loop does not write.
/* What the pure instruction v is, now that its operands are known better than when it was made (a
 * variable of an unrolled loop is a constant in each copy): a constant or one of its operands, else none.
 * Only constants are made here, which have no place.
 */
/// In place: the constant last in a commutative operation, a multiply by a power of two a shift
private void canonical(uint v)
{
    auto i = &ins[v];
    if (i.op < Op.add || i.op > Op.ror || isFloat(i.ty) || i.ty == Ty.none) return;
    const commut = i.op == Op.add || i.op == Op.mul || i.op == Op.and || i.op == Op.or || i.op == Op.xor;
    if (commut && isConst(i.a) && !isConst(i.b)) { const t = i.a; i.a = i.b; i.b = t; }
    if (i.op == Op.and && i.ty >= Ty.i32 && isConst(i.b))
    {   // bits the mask leaves are those from before an extension
        const j = &ins[i.a];
        if ((j.op == Op.zext || j.op == Op.sext) && j.c < 64 && !isConst(j.a))
        {
            const ulong m = i.ty == Ty.i32 ? cast(uint)constVal(i.b) : constVal(i.b);
            if (m < (1UL << j.c) && (i.ty == Ty.i32 || m <= uint.max)) i.a = resolve(j.a);
        }
    }
    if (i.op == Op.mul && isConst(i.b) && !isConst(i.a))
    {
        const bits = 8u << (i.ty & 3);
        const ulong y = constVal(i.b) & (bits == 64 ? ulong.max : (1UL << bits) - 1);
        if (y > 1 && (y & (y - 1)) == 0)
        {
            const k = konst(i.ty, bsfU(y));
            i = &ins[v];
            i.op = Op.shl; i.b = k;
        }
    }
}

/// An upper bound of what the register with the integer value v holds, all of its 64 bits, as far as is known
private ulong regMax(uint v, uint depth = 0)
{
    const i = &ins[v];
    if (isFloatVal(v) || i.ty == Ty.none) return ulong.max;
    const ulong tmax = i.ty == Ty.i32 ? uint.max : ulong.max;       // (an operation on 32 bits clears the rest)
    switch (i.op)
    {
        case Op.konst: return i.ty == Ty.i64 || (constVal(v) >> 32) == 0 ? constVal(v) : ulong.max;
        case Op.load: return i.ty == Ty.i8 ? 0xFF : i.ty == Ty.i16 ? 0xFFFF : tmax;
        case Op.cmp: case Op.fcmp: return 1;
        case Op.zext: return i.c < 64 ? (1UL << i.c) - 1 : ulong.max;
        case Op.sext:
        {
            if (i.ty < Ty.i32) return ulong.max;
            const m = depth < 4 ? regMax(i.a, depth + 1) : ulong.max;
            return i.c < 64 && m < (1UL << (i.c - 1)) ? m : tmax;
        }
        case Op.and:
        {
            if (i.ty < Ty.i32) return ulong.max;
            ulong m = isConst(i.b) ? constVal(i.b) & tmax : tmax;
            if (depth < 4) { const n = regMax(i.a, depth + 1); if (n < m) m = n; }
            return m;
        }
        case Op.shr:
        {
            if (i.ty < Ty.i32 || !isConst(i.b)) return i.ty < Ty.i32 ? ulong.max : tmax;
            ulong m = tmax;
            if (depth < 4) { const n = regMax(i.a, depth + 1); if (n < m) m = n; }
            const k = constVal(i.b) & 0xFF;
            return k < (i.ty == Ty.i32 ? 32 : 64) ? m >> k : tmax;
        }
        case Op.add: case Op.sub: case Op.mul: case Op.or: case Op.xor: case Op.shl: case Op.sar: case Op.neg: case Op.not_:
            return i.ty == Ty.i32 ? tmax : ulong.max;
        default: return ulong.max;
    }
}

private uint foldedValue(uint v)
{
    const op = ins[v].op, ty = ins[v].ty;
    const a = ins[v].a, b = ins[v].b;
    if (op >= Op.add && op <= Op.ror)
    {
        if (isFloat(ty) || ty == Ty.none) return none;
        const ca = isConst(a), cb = isConst(b);
        if (!ca && !cb) return none;
        const bits = 8u << (ty & 3);
        const ulong mask = bits == 64 ? ulong.max : (1UL << bits) - 1;
        const shift = op >= Op.shl;
        if (ca && cb)
        {
            const y = constVal(b) & mask;
            if (shift && y >= bits) return none;
            if (op == Op.rol || op == Op.ror)
            {   // (binop does not fold these, and what it makes instead must not be found by the value numbering)
                const x = constVal(a) & mask;
                const n = cast(uint)(op == Op.rol ? y : (bits - y) % bits);
                return konst(ty, n ? (x << n | x >> (bits - n)) & mask : x);
            }
            return binop(op, ty, a, b);
        }
        if (cb)
        {
            const y = constVal(b) & mask;
            if (op == Op.and && ty >= Ty.i32 && (y & (y + 1)) == 0 && regMax(a) <= y) return a;      // the bits are clear already
            if (y == 0) return op == Op.mul || op == Op.and ? konst(ty, 0) : a;
            if (op == Op.shr && y == 32 && ins[a].op == Op.ipair) { const h = resolve(ins[a].b); if (!isFloatVal(h) && regMax(h) <= uint.max) return h; }
            if (op == Op.shr && ty >= Ty.i32 && y < bits && regMax(a) >> y == 0) return konst(ty, 0);
            if (y == 1 && op == Op.mul) return a;
            if (y == mask && op == Op.and) return a;
            return none;
        }
        const x = constVal(a) & mask;
        if (x == 0) return op == Op.add || op == Op.or || op == Op.xor ? b : op == Op.sub ? none : konst(ty, 0);
        if (x == 1 && op == Op.mul) return b;
        if (x == mask && op == Op.and) return b;
        return none;
    }
    if (op == Op.sel && sameValue(a, b)) return resolve(a);      // (both arms the same)
    if (op == Op.flow || op == Op.fhigh)
    {
        if (ins[a].op == Op.fpair) return resolve(op == Op.flow ? ins[a].a : ins[a].b);
        if (ins[a].op == Op.ipair) { const h = resolve(op == Op.flow ? ins[a].a : ins[a].b); return isFloatVal(h) ? h : none; }
        return isConst(a) ? konst(ty, op == Op.flow ? cast(uint)constVal(a) : constVal(a) >> 32) : none;
    }
    if (op == Op.ipair)
    {
        if (isConst(a) && isConst(b)) return konst(ty, cast(uint)constVal(a) | constVal(b) << 32);
        const x = &ins[a], y = &ins[b];
        const lo = x.op == Op.flow || (x.op == Op.zext && x.c == 32), hi = y.op == Op.fhigh || (y.op == Op.shr && isConst(resolve(y.b)) && constVal(resolve(y.b)) == 32);
        if (!lo || !hi) return none;    // (the operand of another op need not be a value)
        const src = resolve(x.a);
        return src == resolve(y.a) && ins[src].ty == Ty.i64 ? src : none;
    }
    if (op == Op.fpair)
    {
        if (ins[a].op == Op.flow && ins[b].op == Op.fhigh && resolve(ins[a].a) == resolve(ins[b].a)) return resolve(ins[a].a);
        return isConst(a) && isConst(b) ? konst(ty, cast(uint)constVal(a) | constVal(b) << 32) : none;
    }
    if (op == Op.sext || op == Op.zext)
    {
        if (isConst(a)) return ext(op, ty, a, ins[v].c);
        const c = ins[v].c;
        if (op == Op.zext && c == 32 && ins[a].op == Op.ipair) { const h = resolve(ins[a].a); return !isFloatVal(h) && regMax(h) <= uint.max ? h : none; }
        return c < 64 && ty >= Ty.i32 && regMax(a) < (1UL << (op == Op.zext ? c : c - 1)) ? a : none;
    }
    if (op == Op.cmp && !isFloat(ty) && ((isConst(a) && isConst(b)) || a == b))
    {
        const r = cmpop(cast(Cond)ins[v].c, ty, a, b);
        return isConst(r) ? r : none;
    }
    if (op == Op.cmp && !isFloat(ty) && (ins[a].op == Op.sel || ins[b].op == Op.sel))
    {   // the smaller of x and y compared with x
        int decide(uint q, uint k, Cond cond)
        {
            if (ins[q].op != Op.sel || ins[q].ty != ty) return 0;
            const c = resolve(ins[q].c), x = resolve(ins[q].a), y = resolve(ins[q].b);
            if (ins[c].op != Op.cmp || ins[c].ty != ty || (x != k && y != k)) return 0;
            int arm(uint w, int on)
            {
                if (w == k) return thrCompare(ty, cond, 0, 0) ? 1 : -1;
                return on * keyRelation(cmpKey(c), cmpKeyOf(w, k, cond));
            }
            const r = arm(x, 1);
            return r && r == arm(y, -1) ? r : 0;
        }
        int r = decide(a, b, cast(Cond)ins[v].c);
        if (!r) r = decide(b, a, condSwap(cast(Cond)ins[v].c));
        if (r) return konst(Ty.i32, r > 0);
    }
    return none;
}

/* (ext (cmp x y)) != 0 => cmp x y, == 0 => the opposite comparison, in place: a function that
 * returns a comparison as bool was inlined and its result tested
 */
private void stripBoolTest(uint v)
{
    auto i = &ins[v];
    const c = cast(Cond)i.c;
    if ((c != Cond.eq && c != Cond.ne) || isFloat(i.ty)) return;
    uint a = resolve(i.a), b = resolve(i.b);
    if (isConst(a)) { const t = a; a = b; b = t; }
    if (!isConst(b)) return;
    const k = constVal(b);
    if (k != 0 && k != 1) return;
    uint x = a;
    foreach (n; 0 .. 4)
    {
        const op = ins[x].op;
        if (op != Op.zext && op != Op.sext) break;
        if (op == Op.sext && ins[x].c < 2) return;  // sext of one bit makes 1 into -1
        x = resolve(ins[x].a);
    }
    if (x == a && ins[x].op != Op.cmp && ins[x].op != Op.fcmp) return;
    // the tested value is 0 or 1: != 0 and == 1 keep the comparison, == 0 and != 1 negate it
    const keep = (c == Cond.ne) == (k == 0);
    auto j = &ins[x];
    if (j.op == Op.cmp)
    {
        i.ty = j.ty; i.a = resolve(j.a); i.b = resolve(j.b);
        i.c = keep ? j.c : condNot(cast(Cond)j.c);
    }
    else if (j.op == Op.fcmp)
    {
        i.op = Op.fcmp; i.ty = j.ty; i.a = resolve(j.a); i.b = resolve(j.b);
        i.c = keep ? j.c : j.c ^ condNeg;
    }
}

void gvnLicm()
{
    alwaysRun.setLen(B.n); loopWrites.setLen(B.n);
    foreach (b; 0 .. B.n) { alwaysRun[b] = none; loopWrites[b] = 0; }
    if (!kernNoLoadHoist)
        foreach (ri; 0 .. rpoList.n)
        {
            const h = rpoList[ri];
            if (B[h].loop != h || preheader[h] == none) continue;
            // the blocks from the header on, as long as there is only one way to go
            for (uint x = h; ; )
            {
                alwaysRun[x] = h;
                if (B[x].term != Term.jmp) break;
                x = B[x].s0;
                if (B[x].loop != h || x == h) break;
            }
        }
    hashReset();
    hoistNext.setLen(ins.n + 64);
    dirtyBefore.setLen(rpoList.n + 1);
    dirtyBefore[0] = 0;
    foreach (ri; 0 .. rpoList.n) dirtyBefore[ri + 1] = dirtyBefore[ri] + (B[rpoList[ri]].memEpoch != 0);
    {
        import core.stdc.stdlib : getenv;
        __gshared bool inited;
        if (!inited) { inited = true; kernNoLoadCse = getenv("DMD_KERN_NOLOADCSE") !is null; kernNoRefold = getenv("DMD_KERN_NOREFOLD") !is null; }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri];
        auto blk = &B[bi];
        cur = bi;
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            foreach (k; 0 .. ins[p].b) phiops[ins[p].a + k] = resolve(phiops[ins[p].a + k]);
        }
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            Op op = i.op;
            if (op <= Op.globaddr || op == Op.tlsaddr || op == Op.trap || op == Op.callhi) continue;
            if (op == Op.call)
            {
                for (uint k = 0; k < i.b; k += 2) args[i.a + k] = resolve(args[i.a + k]);
                auto ci = &calls[i.c];
                if (!ci.sym) ci.target = resolve(ci.target);
                continue;
            }
            i.a = resolve(i.a);
            if (hasB(op)) i.b = resolve(i.b);
            if (op == Op.sel) i.c = resolve(i.c);       // (in a body expanded here)
            // a scaled index is the second operand of an address
            if (op == Op.add && ins[i.a].op == Op.shl && ins[i.b].op != Op.shl) { const t = i.a; i.a = i.b; i.b = t; }
            if (hcount > (1 << (HBITS - 1))) hashReset();
            if ((op == Op.load || op == Op.store) && ins[i.a].op == Op.add && isConst(ins[i.a].b) && ins[i.a].ty == Ty.i64)
            {   // a constant added to the address goes into the offset
                const long k = cast(long)constVal(ins[i.a].b) + cast(int)i.c;
                if (k == cast(int)k) { i.a = resolve(ins[i.a].a); i.c = cast(uint)cast(int)k; }
            }
            if (op == Op.load && ins[i.a].op == Op.globaddr)
            {   // a load from an immutable table whose bytes are known
                const c = tableLoad(v);
                if (c != none) { i = &ins[v]; i.op = Op.copy; i.a = c; continue; }
                i = &ins[v];
            }
            if (op == Op.load && !kernNoLoadCse)
            {   // a load of what an earlier load read
                uint h = hashKey(Op.load, i.ty, i.a, 0x10AD, i.c);
                for (;; h = (h + 1) & HMASK)
                {
                    if (hstamp[h] != hgen) { hstamp[h] = hgen; htab[h] = v; hcount++; break; }
                    const w = htab[h];
                    const j = &ins[w];
                    if ((j.op == Op.load || j.op == Op.store) && j.ty == i.ty && j.a == i.a && j.c == i.c)
                    {
                        if (j.op == Op.store && !storedAsLoaded(resolve(j.b), i.ty)) htab[h] = v;
                        else if (loadAvailable(w, v, bi)) { i.op = Op.copy; i.a = j.op == Op.store ? resolve(j.b) : w; }
                        else htab[h] = v;
                        break;
                    }
                }
                import dmd.backend.kern.mem : Loc, readable;
                const always = alwaysRun[bi];
                const L = always != none || kernNoLoadHoist ? always : blk.loop;
                if (i.op == Op.load && L != none && preheader[L] != none && !(i.fl & Fvolatile) && definedOutside(i.a, L) &&
                    loopKeeps(L, i.a, cast(int)i.c, tyBytes(i.ty)) &&
                    (always != none || readable(L, Loc(i.a, cast(int)i.c, i.ty))))
                {
                    const target = preheader[L];
                    i.fl |= Fhoisted; blockOf[v] = target; hoistNext[v] = none;
                    i.b = B[target].memEpoch;
                    if (B[target].hoistTail == none) B[target].hoistHead = v; else hoistNext[B[target].hoistTail] = v;
                    B[target].hoistTail = v;
                }
                continue;
            }
            if (op == Op.store && !kernNoLoadCse && !kernNoStoreFwd && v < storeEpoch.n && storeEpoch[v] != none)
            {   // a later load of the same address may read what is stored
                uint h = hashKey(Op.load, i.ty, i.a, 0x10AD, i.c);
                for (;; h = (h + 1) & HMASK)
                {
                    if (hstamp[h] != hgen) { hstamp[h] = hgen; htab[h] = v; hcount++; break; }
                    const j = &ins[htab[h]];
                    if ((j.op == Op.load || j.op == Op.store) && j.ty == i.ty && j.a == i.a && j.c == i.c) { htab[h] = v; break; }
                }
                continue;
            }
            if (!isPureOp(op)) continue;
            if (!kernNoRefold)
            {
                if (op == Op.cmp)
                {
                    stripBoolTest(v);
                    i = &ins[v];
                    if (i.op != op) continue;   // (became a floating point comparison)
                }
                canonical(v);
                i = &ins[v]; op = i.op;
                const f = foldedValue(v);
                i = &ins[v];        // (a constant may have been made)
                if (f != none && f != v) { i.op = Op.copy; i.a = f; continue; }
            }
            // value numbering
            uint h = hashKey(op, i.ty, i.a, i.b, i.c);
            bool replaced = false;
            for (;; h = (h + 1) & HMASK)
            {
                if (hstamp[h] != hgen) { hstamp[h] = hgen; htab[h] = v; hcount++; break; }
                const w = htab[h];
                const j = &ins[w];
                if (j.op == op && j.ty == i.ty && j.a == i.a && j.b == i.b && j.c == i.c)
                {
                    if (dominates(blockOf[w], bi)) { i.op = Op.copy; i.a = w; replaced = true; }
                    else htab[h] = v;
                    break;
                }
            }
            if (replaced) continue;
            // loop-invariant code motion
            uint L = blk.loop, target = none;
            if (L != none && isHoistable(op))
            {
                while (L != none && preheader[L] != none && definedOutside(i.a, L) && (!hasB(op) || definedOutside(i.b, L)))
                {
                    target = preheader[L];
                    L = loopParent[L];
                }
                if (target != none)
                {
                    i.fl |= Fhoisted; blockOf[v] = target; hoistNext[v] = none;
                    if (B[target].hoistTail == none) B[target].hoistHead = v; else hoistNext[B[target].hoistTail] = v;
                    B[target].hoistTail = v;
                }
            }
        }
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            blk.cond = resolve(blk.cond);
            if (blk.retHi != none) blk.retHi = resolve(blk.retHi);
        }
    }
    // operands of phis that come in over back edges may have been replaced since
    foreach (ri; 0 .. rpoList.n)
    {
        for (uint p = B[rpoList[ri]].phiHead; p != none; p = phiNext[p])
        {
            if (ins[p].op != Op.phi) continue;
            foreach (k; 0 .. ins[p].b) phiops[ins[p].a + k] = resolve(phiops[ins[p].a + k]);
        }
    }
}

private void mark(uint v, bool addr = false)
{
    pragma(inline, true);
    uses[v]++;
    if (addr) addrUses[v]++;
    if (!(ins[v].fl & Flive)) { ins[v].fl |= Flive; work.push(v); }
}

/// Mark live instructions from the roots (side effects and block terminators) and count uses
/* A comparison made in the block before the one that branches on it, which only jumps there,
 * moves to the end of the branching block, so that it can be emitted with the branch (blocks
 * that inlining leaves). Call after dce().
 */
void sinkBranchConds()
{
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        auto blk = &B[b];
        if (blk.term != Term.br || blk.npred != 1) continue;
        const c = blk.cond;
        if ((ins[c].op != Op.cmp && ins[c].op != Op.fcmp) || uses[c] != 1 || (ins[c].fl & Fhoisted) || !(ins[c].fl & Flive))
            continue;
        const p = edges[blk.predHead].from;
        if (p == b || blockOf[c] != p || B[p].term != Term.jmp || B[p].s0 != b) continue;
        ins[c].fl |= Fhoisted; blockOf[c] = b; hoistNext[c] = none;
        if (blk.hoistTail == none) blk.hoistHead = c; else hoistNext[blk.hoistTail] = c;
        blk.hoistTail = c;
    }
}

/// Does block b return a floating point aggregate in registers from values (forwardHfaReturns), not memory?
bool hfaForwarded(uint b)
{
    pragma(inline, true);
    return B[b].term == Term.retv && B[b].retHfaN && hfaRetVal.n > b * 4 && hfaRetVal[b * 4] != none;
}

void dce()
{
    auto st_ = SubTime(3);
    const n = ins.n;
    uses.setLen(n); addrUses.setLen(n);
    memset(uses.p, 0, n * 4); memset(addrUses.p, 0, n * 4);
    work.n = 0;
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
        {
            const op = ins[v].op;
            if (op == Op.store || op == Op.call || op == Op.memcpy || op == Op.trap) { ins[v].fl |= Flive; work.push(v); }
        }
        const fwd = hfaForwarded(rpoList[ri]);
        if (blk.term == Term.br || (blk.term == Term.retv && !fwd) || blk.term == Term.sw) mark(blk.cond);
        if (blk.term == Term.retv && blk.retHi != none) mark(blk.retHi);
        if (fwd) foreach (k; 0 .. blk.retHfaN) mark(hfaRetVal[rpoList[ri] * 4 + k]);
    }
    while (work.n)
    {
        const v = work[--work.n];
        const i = &ins[v];
        switch (i.op)
        {
            case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg: case Op.frameaddr: case Op.globaddr: case Op.tlsaddr: case Op.trap: break;
            case Op.phi: foreach (k; 0 .. i.b) mark(phiops[i.a + k]); break;
            case Op.call:
                for (uint k = 0; k < i.b; k += 2) mark(args[i.a + k]);
                if (!calls[i.c].sym) mark(calls[i.c].target);
                break;
            case Op.load: mark(i.a, true); break;
            case Op.store: mark(i.a, true); mark(i.b); break;
            case Op.sel: mark(i.a); mark(i.b); mark(i.c); break;
            default:
                mark(i.a);
                if (hasB(i.op)) mark(i.b);
                break;
        }
    }
}

// ---------------------------------------------------------------- debugging

/// Print the function's instructions by block
void ssaDump(const(char)* title)
{
    import core.stdc.stdio : fprintf, stderr;
    static immutable string[] names = [__traits(allMembers, Op)];
    static immutable string[7] terms = ["none", "jmp", "br", "ret", "retv", "sw", "exit"];
    {
        import dmd.backend.cc : funcsym_p;
        fprintf(stderr, "---- %s %s\n", title, funcsym_p ? funcsym_p.Sident.ptr : "".ptr);
    }
    void one(uint v)
    {
        const i = &ins[v];
        const nm = names[i.op];
        fprintf(stderr, "  %%%u = %.*s.t%d fl=%x a=%d b=%d c=%d", v, cast(int)nm.length, nm.ptr, i.ty, i.fl, i.a, i.b, i.c);
        if (i.op == Op.phi)
        {
            fprintf(stderr, " [");
            foreach (k; 0 .. i.b) fprintf(stderr, " %%%u", phiops[i.a + k]);
            fprintf(stderr, " ]");
        }
        if (i.op == Op.call)
        {
            fprintf(stderr, " (");
            foreach (k; 0 .. i.b / 2) fprintf(stderr, " %%%u@%d", args[i.a + 2 * k], args[i.a + 2 * k + 1]);
            fprintf(stderr, " )");
        }
        fprintf(stderr, "\n");
    }
    foreach (bi; 0 .. B.n)
    {
        const b = &B[bi];
        fprintf(stderr, "B%u: preds", bi);
        for (uint e = b.predHead; e != none; e = edges[e].next) fprintf(stderr, " B%u", edges[e].from);
        fprintf(stderr, "  idom B%d loop B%d\n", b.idom, b.loop);
        for (uint p = b.phiHead; p != none; p = phiNext[p]) one(p);
        for (uint h = b.hoistHead; h != none; h = hoistNext[h]) one(h);
        foreach (v; b.first .. b.last)
            if (ins[v].op != Op.nop && ins[v].op != Op.phi && blockOf[v] == bi) one(v);
        fprintf(stderr, "  %s cond %%%d -> B%d B%d\n", terms[b.term].ptr, b.cond, b.s0, b.s1);
    }
}
