/**
 * Fast backend kernel: lowering of the elem trees of a function to SSA, and the
 * driver that decides which functions the kernel compiles.
 *
 * A function using anything the kernel does not handle is left to the
 * optimizer and the tree code generator: lowering reports it with `bail()` and
 * has no effect outside this module's own tables.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/kern/lower.d, backend/kern/lower.d)
 */

module dmd.backend.kern.lower;

import core.stdc.stdio;
import core.stdc.stdlib : getenv, atexit, atoi;
import core.stdc.string : strcmp, strncmp, strlen, memset;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.cg : tls_get_addr_sym;
import dmd.backend.code;
import dmd.backend.el;
import dmd.backend.global;
import dmd.backend.oper;
import dmd.backend.rtlsym;
import dmd.backend.symbol;
import dmd.backend.ty;
import dmd.backend.type;
import dmd.backend.x86.code_x86;
import dmd.backend.x86.cod1 : FuncParamRegs_create, FuncParamRegs_alloc, paramsize;
import dmd.backend.x86.cod3 : allocretregs;
import dmd.backend.x86.cgcod : cgstate;
import dmd.backend.ee : eecontext;
import dmd.backend.debugprint : oper_str;

import dmd.backend.kern.ssa;
import dmd.backend.go : sinCosSymKind, sinCosFoldValue, sinCosStret, go;

private struct SinCosCall { uint arg, call, hi, res, blk; ubyte kind; }
private __gshared SinCosCall[8] scTab;      // the sin and cos calls a later one can pair with
private __gshared uint scN;
private __gshared bool kernSinCos, kernSinCosTest;
private __gshared bool kernHfaLog;
private __gshared int kernHfaMax = -1, kernHfaSeq;
private struct ScLate { uint call; ubyte kind; bool dbl; }
private __gshared Vec!ScLate scLate;        // the sin and cos calls of the function, for pairSinCosLate

nothrow:

/* The sin and the cos of one value, where the optimizer has shown that it is one value (the
 * same load through a pointer, say) and the first call is always made before the second:
 * the first becomes a call of __sincos_stret and the second its other result. The calls on a
 * straight line with the same operand are paired when they are lowered.
 */
private void pairSinCosLate()
{
    bool paired = false;
    foreach (j; 1 .. scLate.n)
    {
        const cb = scLate[j].call;
        if (ins[cb].op != Op.call || calls[ins[cb].c].reg2 != noReg || !B[blockOf[cb]].reach) continue;
        foreach (k; 0 .. j)
        {
            const ca = scLate[k].call;
            if (scLate[k].kind == scLate[j].kind || scLate[k].dbl != scLate[j].dbl) continue;
            if (ins[ca].op != Op.call || ins[ca + 1].op != Op.nop || !B[blockOf[ca]].reach) continue;
            auto ci = &calls[ins[ca].c];
            if (ci.reg2 != noReg || ins[ca].ty != ins[cb].ty) continue;
            if (resolve(args[ins[ca].a]) != resolve(args[ins[cb].a])) continue;
            if (blockOf[ca] == blockOf[cb] ? ca > cb : !dominates(blockOf[ca], blockOf[cb])) continue;
            // __sincos_stret gives the sine in the first register and the cosine in the second
            ci.sym = cast(void*)sinCosStret(scLate[k].dbl);
            const first = scLate[k].kind == 1 ? fpBase : fpBase + 1;
            ci.reg1 = cast(ubyte)first;
            ci.reg2 = cast(ubyte)(fpBase + 1 - (first - fpBase));
            ins[ca + 1] = Ins(Op.callhi, ins[ca].ty, Fpinned, ca, 0, ci.reg2);
            ins[cb] = Ins(Op.copy, ins[cb].ty, 0, ca + 1, 0, 0);
            paired = true;
            break;
        }
    }
    if (paired) resolveAll();
}

/// What a local symbol or a temporary of the kernel is
struct FrameObj
{
    ubyte state;        // 0 in memory, 1 SSA variable, 2 pair of SSA variables, 3 an aggregate with an SSA variable per field
    ubyte ty;           // state 1: type of the variable
    bool local;         // a stack variable of this function
    bool stackParam;    // passed on the stack: lives in the caller's frame
    bool agg;           // a struct or static array
    bool noFields;      // cannot be held as fields (state 3)
    bool pinned;        // must stay in memory (volatile, a parameter, kept for the debugger)
    ubyte hfa;          // AArch64: the number of floats it is made of, which go in as many registers, else 0
    ubyte nf;           // state 3: number of fields, each an SSA variable
    uint fld;           // state 3: the first of them in `fields`
    uint var;           // first SSA variable
    uint size;
    uint alignment;
    int offset;         // frame offset (set by the emitter); stack parameters: offset among the incoming arguments
}

enum uint outObj = 0x7FFF_FFFF;     // frame object of Op.frameaddr: the outgoing argument area

/// A field of an aggregate that is held as SSA variables
struct Fld { uint off; ubyte ty; }
/// An access of a part of a local aggregate: a scalar of type ty, or (ty none) size bytes of it
struct Acc { uint si, off, size; ubyte ty; }
enum fieldsMaxSize = 64;
enum fieldsMax = 16;

__gshared bool kernNoPromote, kernNoSroa, kernNoFold, kernNoSel, kernNoLoops, kernNoSmallCopy, kernNoUnroll, kernNoFields, kernNoRotate, kernNoHfaFields;
__gshared
{
    Vec!Fld fields;     // the fields of the aggregates in state 3
    private Vec!Acc accs;       // classifySymbols: how the local aggregates are accessed
    private Vec!uint copyClass; // classifySymbols: union-find of the local aggregates copied to each other
    private Vec!uint clsFld;    // per class: its fields in `fields`
    private Vec!ubyte clsN;     // per class: their number, 0: not held as fields
    private Vec!ubyte clsWant;
    Vec!FrameObj frameObjs;     // the symbols of globsym, then temporaries
    uint frameAnchor;           // frame object the value of OPframeptr is the address of, or none
    uint nsym;                  // number of symbols in globsym
    uint maxOutArgs;            // size of the outgoing argument area
    ubyte retReg1, retReg2;     // registers of the function's result
    ubyte fpBase = 16;          // the target's registers: general registers are numbered below it, floating point ones from it
    bool a64;                   // the target is AArch64
    private uint regLim;        // registers are numbered below this
    bool hasCalls;
    bool bailed;
    const(char)* bailWhy;

    Vec!CallArg paramTmp;
    private Vec!uint argTmp;
    private Vec!uint pendTmp;
    private Vec!uint byRefTmp;
    private Vec!uint inblk;          // SSA block of each input block
    private Vec!uint predsLeft;      // input predecessors not yet lowered
    private Vec!uint saveWeight;
    private Vec!ubyte mergeNext;     // per input block: the next one continues its SSA block
    private bool entryGoesOn;
    __gshared bool kernNoMergeBlocks;   // DMD_KERN_NOMERGEBLOCKS
    private Vec!uint ehHandlers;     // SSA blocks of the handlers around the input block being lowered, innermost first
    private Vec!long ehCatch;        // their catch blocks (block*), 0 for a finally
    private uint ehA, ehD;           // at a landing pad: the exception object and the handler number
    private Vec!uint ehIn;           // per input block, two each: ehA and ehD passed on by its only predecessor
    private bool hasTry;
}

/// The block an exception enters the handler of try block t by; null if it is none the kernel knows
private block* handlerEntry(block* t, out bool isCatch)
{
    if (t.bc != BC.try_ || t.Bsucc.length < 2) return null;
    block* h = t.Bsucc[1];
    if (h.bc == BC.jcatch) { isCatch = true; return h; }
    if (h.bc == BC.finally_ && h.Bsucc.length >= 2 && h.Bsucc[0].bc == BC.lpad) return h.Bsucc[0];
    return null;
}

/// The successors control really flows to from input block b
private uint realSuccs(block* b, ref block*[2] two)
{
    const n = cast(uint)b.Bsucc.length;
    switch (b.bc)
    {
        case BC.iftrue: if (n != 2) return 0; two[0] = b.Bsucc[0]; two[1] = b.Bsucc[1]; return 2;
        case BC.goto_: case BC.try_: case BC.jcatch: case BC.lpad: if (n < 1) return 0; two[0] = b.Bsucc[0]; return 1;
        case BC.finally_: if (n < 2) return 0; two[0] = b.Bsucc[1]; return 1;
        case BC.finRet: if (!b.Bnext) return 0; two[0] = b.Bnext; return 1;
        default: return 0;
    }
}

private uint pushCall(ref CallInfo ci)
{
    ci.epoch = B[cur].memEpoch;
    ci.inTry = ehHandlers.n != 0;
    return calls.push(ci);
}

/// After a call in a try block: the call ends its block, which the handlers are successors of
private void invokeSplit()
{
    if (!ehHandlers.n || bailed) return;
    if (cast(ulong)B.n * nvar > (1 << 24)) { bail("too many variables"); return; }
    const nb = newBlock();
    endBlock();
    B[cur].term = Term.inv; B[cur].s0 = swsucc.n; B[cur].s1 = 1 + ehHandlers.n;
    swsucc.push(nb); swval.push(0); addEdge(cur, nb);
    foreach (k; 0 .. ehHandlers.n)
    {
        swsucc.push(ehHandlers[k]); swval.push(ehCatch[k]); addEdge(cur, ehHandlers[k]);
    }
    sealBlock(nb); startBlock(nb);
}

void bail(const(char)* why)
{
    if (!bailed) { bailed = true; bailWhy = why; }
}

// ---------------------------------------------------------------- types

enum K : ubyte { void_, int_, flt, pair, agg, bad }
struct TI { K kind; ubyte ty; uint size; }

TI tinfo(tym_t ety, type* et)
{
    const tyb = tybasic(ety);
    // the answers for the types that are not aggregates, made once
    __gshared TI[TYMAX] table;
    __gshared bool tableMade;
    if (tyb != TYstruct && tyb != TYarray && tyb < TYMAX)
    {
        if (!tableMade)
        {
            foreach (t; 0 .. TYMAX)
                if (t != TYstruct && t != TYarray) table[t] = tinfoScalar(cast(tym_t) t);
            tableMade = true;
        }
        return table[tyb];
    }
    return tinfoScalar(ety, et);
}

private TI tinfoScalar(tym_t ety, type* et = null)
{
    const tyb = tybasic(ety);
    if (tyb == TYvoid || tyb == TYnoreturn) return TI(K.void_, Ty.none, 0);
    if (tyb == TYstruct || tyb == TYarray)
    {
        if (!et) return TI(K.bad, Ty.none, 0);
        return TI(K.agg, Ty.i64, cast(uint)type_size(et));
    }
    if (tyvector(tyb)) return TI(K.bad, Ty.none, 0);
    const sz = tysize(tyb);
    if (tyfloating(tyb))
    {
        if (tyb == TYfloat || tyb == TYifloat) return TI(K.flt, Ty.f32, 4);
        if (tyb == TYdouble || tyb == TYidouble || tyb == TYdouble_alias) return TI(K.flt, Ty.f64, 8);
        // (what cgelem makes of an aggregate in two floating point registers; nothing here computes with complex numbers)
        if (tyb == TYcdouble && config.target_cpu != TARGET_AArch64) return TI(K.agg, Ty.i64, 16);
        return TI(K.bad, Ty.none, 0);
    }
    switch (sz)
    {
        case 1: return TI(K.int_, Ty.i8, 1);
        case 2: return TI(K.int_, Ty.i16, 2);
        case 4: return TI(K.int_, Ty.i32, 4);
        case 8: return TI(K.int_, Ty.i64, 8);
        case 16: return TI(K.pair, Ty.i64, 16);
        default: return TI(K.bad, Ty.none, 0);
    }
}
TI tinfo(elem* e)
{
    const tyb = tybasic(e.Ety);
    if ((tyb == TYstruct || tyb == TYarray) && !e.ET)
    {
        /* An aggregate without its type, as an instance of a class on the stack:
         * the size is that of the variable or of what is assigned
         */
        switch (e.Eoper)
        {
            case OPvar:
            {
                auto t = e.Vsym.Stype;
                const tb = tybasic(t.Tty);
                if (e.Voffset == 0 && (tb == TYstruct || tb == TYarray))
                    return TI(K.agg, Ty.i64, cast(uint)type_size(t));
                break;
            }
            case OPeq: case OPstreq:
            {
                const ti = tinfo(e.E1);
                return ti.kind == K.agg ? ti : tinfo(e.E2);
            }
            case OPcomma:
                return tinfo(e.E2);
            default:
                break;
        }
    }
    if (tyb == TYcdouble && !a64)
    {   /* x86-64: cgelem gives an aggregate that goes in two floating point registers this type,
         * whatever it is made of
         */
        type* t = e.ET;
        if (!t && e.Eoper == OPvar && e.Voffset == 0) t = e.Vsym.Stype;
        if (!t && (e.Eoper == OPeq || e.Eoper == OPstreq || e.Eoper == OPcomma))
        {
            const ti = e.Eoper == OPcomma ? tinfo(e.E2) : tinfo(e.E1);
            if (ti.kind == K.agg) return ti;
        }
        if (t && tyaggregate(t.Tty)) return TI(K.agg, Ty.i64, cast(uint)type_size(t));
    }
    return tinfo(e.Ety, e.ET);
}

ubyte ityOfSize(uint sz) { switch (sz) { case 1: return Ty.i8; case 2: return Ty.i16; case 4: return Ty.i32; default: return Ty.i64; } }

private bool isStackClass(SC c)
{
    return c == SC.auto_ || c == SC.register || c == SC.fastpar || c == SC.parameter || c == SC.regpar ||
           c == SC.shadowreg || c == SC.bprel || c == SC.pseudo || c == SC.stack;
}

/// x86-64: whether the first 8 bytes of an aggregate go in a floating point register
private bool sseAggregate(type* t)
{
    import dmd.backend.x86.cod1 : argtypes;
    if (tybasic(t.Tty) == TYcdouble) return true;
    if (tybasic(t.Tty) == TYstruct)
    {
        const st = t.Ttag.Sstruct;
        return st.Sarg1type && tyfloating(st.Sarg1type.Tty) != 0;
    }
    if (tybasic(t.Tty) != TYarray) return false;
    type* t1, t2;
    argtypes(t, t1, t2);
    return t1 && tyfloating(t1.Tty);
}

uint localIndex(Symbol* s)
{
    const n = s.Ssymnum;
    if (n < nsym && globsym[n] is s && frameObjs[cast(uint)n].local) return cast(uint)n;
    return none;
}

// ---------------------------------------------------------------- which symbols become SSA variables

private __gshared uint scanAssignOp;       // the assignment whose target scan() looks at

private void access(Symbol* s, targ_size_t off, TI ti, bool write)
{
    const si = localIndex(s);
    if (si == none) return;
    auto fo = &frameObjs[si];
    // what holding an aggregate as fields takes
    bool asFields = false;
    if (fo.agg && !fo.noFields && off < fo.size && ti.size <= fo.size - off)
    {
        const o = cast(uint)off;
        const wsize = ti.kind == K.pair ? 16 : 8;
        if (fo.hfa && ((ti.kind == K.int_ && ti.ty == Ty.i64) || ti.kind == K.pair) && o % 4 == 0)
        {   // floats copied as one or two words: a copy of fields, where the tree is one that is lowered so
            if (!write || scanAssignOp == OPeq || scanAssignOp == OPstreq)
            {
                if (!(o == 0 && wsize == fo.size)) accs.push(Acc(si, o, wsize, Ty.none));
                asFields = true;
            }
        }
        else if (ti.kind == K.int_ || ti.kind == K.flt) { accs.push(Acc(si, o, ti.size, ti.ty)); asFields = true; }
        else if (ti.kind == K.pair) { accs.push(Acc(si, o, 8, Ty.i64)); accs.push(Acc(si, o + 8, 8, Ty.i64)); asFields = true; }
        else if (ti.kind == K.agg)
        {
            if (ti.size && !(o == 0 && ti.size == fo.size)) accs.push(Acc(si, o, ti.size, Ty.none));
            asFields = true;
        }
    }
    if (fo.agg && !asFields) fo.noFields = true;
    if (fo.state == 3) { if (!asFields) fo.state = 0; return; }
    const before = fo.state;
    scope (exit) if (before && !fo.state && asFields) fo.state = 3;
    if (fo.state == 1)
    {
        // an integer part of an integer or of a small aggregate is read and written by shifts and masks
        const field = ti.kind == K.int_ && !isFloat(ti.ty) && !isFloat(fo.ty) && off + ti.size <= fo.size && !kernNoSroa;
        const partial = field || (!write && ti.kind == K.int_ && !isFloat(fo.ty) && ti.size < fo.size && off == 0);
        if (ti.kind == K.agg) { if (!fo.agg || off != 0 || ti.size != fo.size) fo.state = 0; }
        else if (field) { }
        else if (off != 0 || (ti.kind != K.int_ && ti.kind != K.flt) || (ti.size != fo.size && !partial) || isFloat(ti.ty) != isFloat(fo.ty))
            fo.state = 0;
    }
    else if (fo.state == 2)
    {
        if (ti.kind == K.agg) { if (!fo.agg || !((off == 0 && ti.size == 16) || ((off == 0 || off == 8) && ti.size == 8))) fo.state = 0; }
        else if (!((off == 0 && ti.kind == K.pair) || ((off == 0 || off == 8) && ti.kind == K.int_ && (ti.size == 8 || !write))))
            fo.state = 0;
    }
}

private bool opSupported(uint op)
{
    switch (op)
    {
        case OPadd: case OPmin: case OPmul: case OPdiv: case OPmod: case OPshr: case OPshl: case OPand: case OPxor: case OPor: case OPashr:
        case OPnot: case OPbool: case OPcom: case OPcond: case OPcomma: case OPoror: case OPandand: case OPind: case OPaddr: case OPneg: case OPuadd:
        case OPvoid: case OPabs: case OPsqrt: case OPmemcpy: case OPmemcmp: case OPmemset:
        case OPbsf: case OPbsr: case OPbswap: case OProl: case OPror: case OPbtst:
        case OPstreq: case OPnegass: case OPpostinc: case OPpostdec: case OPeq:
        case OPaddass: case OPminass: case OPmulass: case OPdivass: case OPmodass: case OPshrass: case OPshlass: case OPandass: case OPxorass: case OPorass: case OPashrass:
        case OPle: case OPgt: case OPlt: case OPge: case OPeqeq: case OPne:
        case OPd_s32: case OPs32_d: case OPd_u32: case OPu32_d: case OPd_s64: case OPs64_d: case OPd_u64: case OPu64_d: case OPd_f: case OPf_d:
        case OPd_s16: case OPd_u16:
        case OPs16_32: case OPu16_32: case OP32_16: case OPu8_16: case OPs8_16: case OP16_8: case OPu32_64: case OPs32_64: case OP64_32:
        case OPu64_128: case OPs64_128: case OP128_64: case OPmsw:
        case OPparam: case OPcall: case OPucall: case OPcallns: case OPucallns: case OPstrpar:
        case OPconst: case OPrelconst: case OPvar: case OPcolon: case OPstring: case OPnullptr: case OPhalt:
        case OPpair: case OPrpair: case OPframeptr:
            return true;
        default:
            return false;
    }
}

/// The local aggregate that the lvalue t is, from its start; else none
private uint wholeLocal(elem* t)
{
    if (t.Eoper == OPind && t.E1.Eoper == OPrelconst) t = t.E1;
    else if (t.Eoper != OPvar) return none;
    if (t.Voffset) return none;
    const si = localIndex(t.Vsym);
    return si != none && frameObjs[si].agg ? si : none;
}

private uint classOf(uint i)
{
    while (copyClass[i] != i) { copyClass[i] = copyClass[copyClass[i]]; i = copyClass[i]; }
    return i;
}

/// Local aggregates that are copied to each other get the same fields, so that the copy is one of variables
private void noteCopy(elem* e)
{
    const a = wholeLocal(e.E1);
    if (a == none) return;
    elem* t = e.E2;
    for (;;)
    {
        if (t.Eoper == OPcomma) t = t.E2;
        else if (t.Eoper == OPstreq || t.Eoper == OPeq) t = t.E1;
        else break;
    }
    const b = wholeLocal(t);
    if (b == none || frameObjs[a].size != frameObjs[b].size) return;
    const ca = classOf(a), cb = classOf(b);
    if (ca != cb) copyClass[ca] = cb;
}

// qsort is only nothrow in newer versions of druntime (since 2.081.0; the bootstrap compiler is older)
private alias QsortCmp = extern(C) int function(scope const void*, scope const void*) nothrow;
private extern(C) void qsort(scope void* base, size_t nmemb, size_t size, QsortCmp compar) nothrow @nogc;

private extern (C) int accCmp(scope const void* pa, scope const void* pb)
{
    auto a = cast(const(Acc)*)pa, b = cast(const(Acc)*)pb;
    if (a.si != b.si) return a.si < b.si ? -1 : 1;
    if (a.off != b.off) return a.off < b.off ? -1 : 1;
    return cast(int)a.ty - cast(int)b.ty;
}

/// The fields of class r from its accesses accs[i .. j]: the scalars accessed, and integers for the rest
private void partition(uint r, uint i, uint j)
{
    const size = frameObjs[r].size;
    Fld[fieldsMax] f;
    uint nf = 0;
    foreach (k; i .. j)
    {
        const a = accs[k];
        if (a.ty == Ty.none) continue;
        if (nf && f[nf - 1].off == a.off) { if (f[nf - 1].ty != a.ty) return; continue; }
        if (nf && f[nf - 1].off + tyBytes(f[nf - 1].ty) > a.off) return;
        if (nf == fieldsMax) return;
        f[nf++] = Fld(a.off, a.ty);
    }
    if (!nf) return;        // only ever copied: memory does that best
    // a part that is copied is made of whole fields
    foreach (k; i .. j)
    {
        const a = accs[k];
        if (a.ty != Ty.none) continue;
        foreach (q; 0 .. nf)
        {
            const fo = f[q].off, fe = fo + tyBytes(f[q].ty);
            if (fo < a.off + a.size && fe > a.off && !(fo >= a.off && fe <= a.off + a.size)) return;
        }
    }
    Fld[fieldsMax] g;
    uint ng = 0, pos = 0, q = 0;
    while (pos < size)
    {
        if (ng == fieldsMax) return;
        if (q < nf && f[q].off == pos) { g[ng++] = f[q]; pos += tyBytes(f[q].ty); q++; continue; }
        uint next = q < nf ? f[q].off : size;
        foreach (k; i .. j)
        {
            const a = accs[k];
            if (a.ty != Ty.none) continue;
            if (a.off > pos && a.off < next) next = a.off;
            if (a.off + a.size > pos && a.off + a.size < next) next = a.off + a.size;
        }
        uint chunk = 8;
        while (chunk > next - pos) chunk >>= 1;
        g[ng++] = Fld(pos, ityOfSize(chunk));
        pos += chunk;
    }
    clsFld[r] = fields.n;
    foreach (k; 0 .. ng) fields.push(g[k]);
    clsN[r] = cast(ubyte)ng;
}

/// Decide which local aggregates are held as fields (state 3), and what their fields are
private void buildFields()
{
    clsWant.setLen(nsym); clsFld.setLen(nsym); clsN.setLen(nsym);
    bool any = false;
    foreach (i; 0 .. nsym) { clsWant[i] = 0; clsN[i] = 0; }
    foreach (i; 0 .. nsym)
        if (frameObjs[i].state == 3) { clsWant[classOf(i)] = 1; any = true; }
    if (!any) return;
    foreach (k; 0 .. accs.n) accs[k].si = classOf(accs[k].si);
    qsort(accs.p, accs.n, Acc.sizeof, &accCmp);
    for (uint i = 0; i < accs.n; )
    {
        uint j = i + 1;
        while (j < accs.n && accs[j].si == accs[i].si) j++;
        if (clsWant[accs[i].si]) partition(accs[i].si, i, j);
        i = j;
    }
    foreach (i; 0 .. nsym)
    {
        auto fo = &frameObjs[i];
        const r = classOf(i);
        if (clsWant[r] && clsN[r] && fo.agg && !fo.noFields && fo.state != 0 && fo.size == frameObjs[r].size)
        {
            fo.state = 3; fo.fld = clsFld[r]; fo.nf = clsN[r];
        }
        else if (fo.state == 3) fo.state = 0;
    }
}

private void scan(elem* e, bool write = false)
{
    for (;;)
    {
        const op = e.Eoper;
        if (!opSupported(op)) { bail(oper_str(op)); return; }
        if (op == OPstreq || op == OPeq) noteCopy(e);
        if (OTbinary(op))
        {
            if (OTassign(op)) scanAssignOp = op;
            scan(e.E1, OTassign(op) != 0);
            e = e.E2;
            write = false;
            continue;
        }
        if (OTunary(op))
        {
            elem* e1 = e.E1;
            if (op == OPind && e1.Eoper == OPrelconst && localIndex(e1.Vsym) != none)
            {   // *(&local): an access of the local
                access(e1.Vsym, e1.Voffset, tinfo(e), write || OTassign(op));
                return;
            }
            if (OTassign(op)) { scanAssignOp = op; scan(e1, true); return; }
            if (op == OPaddr)
            {   // the address of what a comma or an assignment leaves
                elem* t = e1;
                while (t.Eoper == OPcomma || t.Eoper == OPstreq || t.Eoper == OPeq) t = t.Eoper == OPcomma ? t.E2 : t.E1;
                if (t.Eoper == OPvar) { const si = localIndex(t.Vsym); if (si != none) frameObjs[si].state = 0; }
            }
            e = e1;
            write = false;
            continue;
        }
        if (op == OPrelconst)
        {
            const si = localIndex(e.Vsym);
            if (si != none) frameObjs[si].state = 0;
        }
        else if (op == OPvar)
            access(e.Vsym, e.Voffset, tinfo(e), write);
        return;
    }
}

/// Fill frameObjs for the symbols of globsym. Returns the number of SSA variables.
private uint classifySymbols(block* startblock)
{
    classifyInit();
    if (bailed) return 0;
    for (block* b = startblock; b; b = b.Bnext)
    {
        if (b.Belem) scan(b.Belem);
        if (bailed) return 0;
    }
    return classifyFinish();
}

/// The frame objects of the symbols of globsym, before their accesses are looked at
private void classifyInit()
{
    nsym = cast(uint)globsym.length;
    frameObjs.setLen(nsym);
    accs.n = 0; fields.n = 0;
    // (bisecting: only the first kernHfaMax functions that have float aggregates hold them as fields)
    const hfaOn = !kernNoHfaFields && (kernHfaMax < 0 || kernHfaSeq < kernHfaMax);
    bool hfaUsed = false;
    copyClass.setLen(nsym);
    foreach (i; 0 .. nsym) copyClass[i] = i;
    foreach (i; 0 .. nsym)
    {
        Symbol* s = globsym[i];
        FrameObj fo;
        const cls = s.Sclass;
        fo.offset = -1;
        if (cls == SC.auto_ || cls == SC.register || cls == SC.fastpar || cls == SC.parameter)
        {
            fo.local = true;
            fo.stackParam = cls == SC.parameter;
            const ti = tinfo(s.ty(), s.Stype);
            fo.size = cast(uint)type_size(s.Stype);
            fo.alignment = Symbol_Salignsize(*s);
            if (fo.alignment > 16) bail("alignment");
            if (tyvector(tybasic(s.ty()))) bail("vector variable");
            /* Without optimization, the variables of the source stay in memory, where a
             * debugger finds them
             */
            const keep = config.fulltypes && !(config.flags4 & CFG4optimized) &&
                (!(s.Sident.ptr[0] == '_' && (s.Sident.ptr[1] == '_' || s.Sident.ptr[1] == 'T')) ||
                 strcmp(s.Sident.ptr, "__closptr") == 0);   // which locates the variables of a closure
            fo.pinned = (s.ty() & mTYvolatile) || keep || cls == SC.parameter;
            if ((s.ty() & mTYvolatile) || keep) fo.state = 0;
            else if (ti.kind == K.int_ || ti.kind == K.flt) { fo.state = 1; fo.ty = ti.ty; }
            else if (ti.kind == K.pair) fo.state = 2;
            else if (ti.kind == K.agg && !a64 && fo.size <= 16 && sseAggregate(s.Stype))
            {   // what goes in floating point registers is left to promoteFrameObjects(), which knows halves of them
                fo.agg = true; fo.noFields = true; fo.state = 0;
            }
            else if (ti.kind == K.agg && !kernNoSroa)
            {   // a small aggregate that is only used whole, or as one or two words
                fo.agg = true;
                if (fo.size == 16 && fo.alignment <= 8) fo.state = 2;
                else if (fo.size == 1 || fo.size == 2 || fo.size == 4 || fo.size == 8) { fo.state = 1; fo.ty = ityOfSize(fo.size); }
                else if (fo.size && fo.size <= fieldsMaxSize) fo.state = 3;
                /* AArch64: an aggregate of floats is a variable per float from the start. As one or
                 * two words it would be read whole right after its floats were stored, as when it
                 * arrives in or is returned in registers, which the processor cannot forward
                 */
                uint hn, he;
                if (a64 && !kernNoFields && hfaOn && a64HfaMem(s.ty(), s.Stype, hn, he) && he == 4 && fo.size == hn * 4)
                {
                    fo.state = 3; fo.hfa = cast(ubyte)hn; hfaUsed = true;
                    foreach (k; 0 .. hn) accs.push(Acc(i, k * 4, 4, Ty.f32));
                }
                // (a parameter stays as it arrives, but for floats in registers)
                if (kernNoFields || ((cls == SC.fastpar || cls == SC.parameter) && !(fo.hfa && cls == SC.fastpar)))
                { fo.noFields = true; if (fo.state == 3) fo.state = 0; }
            }
            if (cls == SC.fastpar)
            {
                const r1 = s.Spreg, r2 = s.Spreg2;
                if (r1 >= regLim) bail("fastpar register");
                if (fo.state == 1 && (r2 != NOREG || (r1 >= fpBase) != isFloat(fo.ty))) fo.state = 0;
                if (fo.state == 2 && (r2 >= fpBase || r1 >= fpBase)) fo.state = 0;
                if (r2 != NOREG && r2 >= regLim) bail("fastpar register");
                if (a64 && !a64RegsOk(s.ty(), s.Stype))
                {
                    uint hn, he;
                    if (fo.hfa && fo.state == 3) { }
                    else if (a64ByRef(s.ty(), s.Stype) || a64HfaMem(s.ty(), s.Stype, hn, he)) fo.state = 0;
                    else bail("aggregate parameter");
                }
            }
        }
        else if (cls == SC.static_ || cls == SC.locstat || cls == SC.global || cls == SC.extern_ || cls == SC.comdat || cls == SC.comdef)
        { }
        else if (cls == SC.pseudo && hasTry)
        { }     // a register as the unwinder leaves it at a landing pad
        else
            bail("symbol class");
        frameObjs[i] = fo;
    }
    if (hfaUsed)
    {
        if (kernHfaLog) printf("HFA %d %s\n", kernHfaSeq, funcsym_p ? funcsym_p.Sident.ptr : "".ptr);
        kernHfaSeq++;
    }
}

/// After the accesses: the fields of the aggregates and the SSA variables. Returns their number.
private uint classifyFinish()
{
    buildFields();
    // a parameter arriving as floats in registers is held as fields only if those are its floats
    foreach (i; 0 .. nsym)
    {
        auto fo = &frameObjs[i];
        if (fo.state != 3 || !fo.hfa || globsym[i].Sclass != SC.fastpar) continue;
        bool same = fo.nf == fo.hfa;
        if (same) foreach (k; 0 .. fo.nf) if (fields[fo.fld + k].off != k * 4 || fields[fo.fld + k].ty != Ty.f32) same = false;
        if (!same) fo.state = 0;
    }
    uint nv = 0;
    varTy.n = 0;
    foreach (i; 0 .. nsym)
    {
        auto fo = &frameObjs[i];
        if (fo.state == 3) { fo.var = nv; nv += fo.nf; foreach (k; 0 .. fo.nf) varTy.push(fields[fo.fld + k].ty); }
        else if (fo.state == 1) { fo.var = nv++; varTy.push(fo.ty); }
        else if (fo.state == 2) { fo.var = nv; nv += 2; varTy.push(Ty.i64); varTy.push(Ty.i64); }
    }
    return nv;
}

uint newTemp(uint size, uint alignment = 8)
{
    FrameObj fo;
    fo.local = true; fo.size = size; fo.alignment = alignment; fo.offset = -1;
    return frameObjs.push(fo);
}

// ---------------------------------------------------------------- values

/// The value of a tree: one or two SSA values, or (addr) the address of an aggregate in memory
struct V { uint lo = none, hi = none; bool addr; }

uint val(uint v) { return v == none ? konst(Ty.i64, 0) : v; }

uint frameAddr(uint obj, int off) { return pure_(Op.frameaddr, Ty.i64, cast(uint)off, 0, obj); }

/// Address of symbol s as a base and an offset
Addr symAddr(Symbol* s, targ_size_t offset)
{
    const long off = cast(long)offset;
    if (off != cast(int)off) { bail("symbol offset"); return Addr(konst(Ty.i64, 0), 0); }
    const si = localIndex(s);
    if (si != none) return Addr(frameAddr(si, 0), cast(int)off);
    if (isStackClass(s.Sclass)) { bail("variable of another frame"); return Addr(konst(Ty.i64, 0), 0); }
    if ((s.ty() & mTYthread) || s.Sfl == FL.tlsdata) { bail("thread local"); return Addr(konst(Ty.i64, 0), 0); }
    const p = cast(size_t)cast(void*)s;
    return Addr(pure_(Op.globaddr, Ty.i64, 0, cast(uint)p, cast(uint)(cast(ulong)p >> 32)), cast(int)off);
}

/// Address of global symbol s, the way the tree code makes it (PIC: through the GOT where needed)
uint globalAddress(Symbol* s)
{
    import dmd.backend.elpicpie : el_ptr;
    elem* e = el_ptr(s);
    const V v = lower(e);
    el_free(e);
    return val(v.lo);
}

/// Address of symbol s as a value
uint symValue(Symbol* s, targ_size_t offset)
{
    const a = symAddr(s, offset);
    if (bailed) return a.base;
    const i = &ins[a.base];
    return pure_(i.op, Ty.i64, cast(uint)a.off, i.b, i.c);
}

private bool safeToOverread(uint base)
{
    return ins[base].op == Op.frameaddr && ins[base].c != outObj && !frameObjs[ins[base].c].stackParam;
}

/// An aggregate held in registers, put in memory: gives its address
uint aggToMemory(V v)
{
    if (v.addr) return v.lo;
    const t = newTemp(16);
    const fa = frameAddr(t, 0);
    if (v.lo != none) store(isFloat(ins[v.lo].ty) ? ins[v.lo].ty : Ty.i64, Addr(fa, 0), v.lo);
    if (v.hi != none) store(isFloat(ins[v.hi].ty) ? ins[v.hi].ty : Ty.i64, Addr(fa, 8), v.hi);
    return fa;
}

/// AArch64: whether the kernel handles how a value of this type is passed or returned in registers
bool a64RegsOk(tym_t ty, type* t)
{
    import dmd.backend.arm.cod1 : holdsAggregate, aarch64Aggregate, AggregateABI;
    if (!holdsAggregate(ty, t)) return true;
    const a = aarch64Aggregate(t);
    final switch (a.kind)
    {
        case AggregateABI.Kind.none: case AggregateABI.Kind.gpr: return true;
        case AggregateABI.Kind.hfa: return a.nregs == 1 || (a.nregs == 2 && a.esz == 8);
        case AggregateABI.Kind.byRef: return false;
    }
}

/// AArch64: whether a value of this type goes in up to four floating point registers that a64RegsOk() turns down
bool a64HfaMem(tym_t ty, type* t, out uint n, out uint esz)
{
    import dmd.backend.arm.cod1 : holdsAggregate, aarch64Aggregate, AggregateABI;
    if (!holdsAggregate(ty, t) || a64RegsOk(ty, t)) return false;
    const a = aarch64Aggregate(t);
    if (a.kind != AggregateABI.Kind.hfa || (a.esz != 4 && a.esz != 8)) return false;
    n = a.nregs; esz = a.esz;
    return true;
}

/// AArch64: whether a value of this type is passed as the address of a copy
private bool a64ByRef(tym_t ty, type* t)
{
    import dmd.backend.arm.cod1 : holdsAggregate, aarch64Aggregate, AggregateABI;
    return holdsAggregate(ty, t) && aarch64Aggregate(t).kind == AggregateABI.Kind.byRef;
}

/// AArch64: the registers a value of this type is returned in. Returns false if the kernel does not handle it.
private bool a64RetRegs(tym_t ty, type* t, tym_t tyf, out reg_t r1, out reg_t r2)
{
    import dmd.backend.arm.cod1 : holdsAggregate, aarch64Aggregate, AggregateABI;
    r1 = r2 = NOREG;
    if (holdsAggregate(ty, t))
    {
        const a = aarch64Aggregate(t);
        final switch (a.kind)
        {
            case AggregateABI.Kind.none: break;
            case AggregateABI.Kind.gpr: r1 = 0; if (a.nregs > 1) r2 = 1; return true;
            case AggregateABI.Kind.hfa:
                if (!(a.nregs == 1 || (a.nregs == 2 && a.esz == 8))) return false;
                r1 = 32; if (a.nregs > 1) r2 = 33;
                return true;
            case AggregateABI.Kind.byRef: return false;
        }
    }
    allocretregs(cgstate, ty, t, tyf, r1, r2);
    return true;
}

/// An aggregate of `size` bytes, as the one or two values that go in registers reg1 and reg2
V aggToRegs(V v, uint size, reg_t reg1, reg_t reg2)
{
    if (!v.addr)
    {
        bool fits(uint x, reg_t r) { return x == none || r == NOREG || isFloat(ins[x].ty) == (r >= fpBase); }
        if (fits(v.lo, reg1) && fits(v.hi, reg2)) return v;
        v.lo = aggToMemory(v); v.hi = none; v.addr = true;
    }
    Addr a = splitAddr(v.lo);
    const n1 = size < 8 ? size : 8;
    const n2 = size > 8 ? size - 8 : 0;
    bool exact(uint n, reg_t r) { return r >= fpBase ? (n == 4 || n == 8) : (n == 1 || n == 2 || n == 4 || n == 8); }
    if (!safeToOverread(a.base) && (!exact(n1, reg1) || (reg2 != NOREG && !exact(n2, reg2))))
    {   // copy to a temporary that may be read in whole registers
        const t = newTemp(16);
        const fa = frameAddr(t, 0);
        emitRaw(Op.memcpy, Ty.none, fa, joinAddr(a), size, Fpinned);
        clobberMemory();
        a = Addr(fa, 0);
    }
    ubyte pty(uint n, reg_t r) { return r >= fpBase ? (n == 4 ? Ty.f32 : Ty.f64) : safeToOverread(a.base) ? Ty.i64 : ityOfSize(n); }
    V r;
    r.lo = load(pty(n1, reg1), a);
    if (reg2 != NOREG) r.hi = load(pty(n2, reg2), Addr(a.base, a.off + 8));
    return r;
}

/// Store the aggregate v of `size` bytes at dst
void aggStore(uint dst, V v, uint size)
{
    if (size == 0) return;
    if (v.addr)
    {
        if (v.lo == dst) return;
        aggCopy(dst, v.lo, size);
        return;
    }
    const n1 = size < 8 ? size : 8;
    const n2 = size > 8 ? size - 8 : 0;
    // the low float of a double is all there is to store of it
    if (n1 == 4 && v.lo != none && ins[v.lo].ty == Ty.f64) v.lo = pure_(Op.flow, Ty.f32, v.lo, 0, 0);
    if (n2 == 4 && v.hi != none && ins[v.hi].ty == Ty.f64) v.hi = pure_(Op.flow, Ty.f32, v.hi, 0, 0);
    bool exact(uint n, uint x) { return isFloat(ins[x].ty) ? n == (ins[x].ty == Ty.f32 ? 4 : 8) : (n == 1 || n == 2 || n == 4 || n == 8); }
    if (v.lo == none || !exact(n1, v.lo) || (v.hi != none && !exact(n2, v.hi)) || (n2 && v.hi == none))
    {
        aggCopy(dst, aggToMemory(v), size);
        return;
    }
    const a = splitAddr(dst);
    store(isFloat(ins[v.lo].ty) ? ins[v.lo].ty : ityOfSize(n1), a, v.lo);
    if (v.hi != none) store(isFloat(ins[v.hi].ty) ? ins[v.hi].ty : ityOfSize(n2), Addr(a.base, a.off + 8), v.hi);
}

enum inlineCopyMax = 160;      // 16 bytes go with two instructions

/// Copy size bytes from src to dst
void aggCopy(uint dst, uint src, uint size)
{
    if (size == 0 || dst == src) return;
    {   /* from memory into a small local: word by word, so that the local can be held in registers
         * (a copy between two locals stays one instruction: promotion follows it as it is)
         */
        const d = resolve(dst), sr = resolve(src);
        if (size <= 64 && !kernNoWordCopy && ins[d].op == Op.frameaddr && ins[d].c < frameObjs.n && frameObjs[ins[d].c].local &&
            !frameObjs[ins[d].c].pinned && ins[sr].op != Op.frameaddr)
        {
            const da = splitAddr(dst), sa = splitAddr(src);
            uint o = 0;
            foreach (w; [8u, 4u, 2u, 1u])
                for (; o + w <= size; o += w)
                {
                    const ty = ityOfSize(w);
                    const v = load(ty, Addr(sa.base, sa.off + o));
                    store(ty, Addr(da.base, da.off + o), v);
                }
            return;
        }
    }
    if (size <= inlineCopyMax)
    {
        emitRaw(Op.memcpy, Ty.none, dst, src, size, Fpinned);
        clobberMemory();
        return;
    }
    libCall(RTLSYM.MEMCPY, dst, src, konst(Ty.i64, size), Ty.none);
}

/// Call a C library function with up to three integer arguments
uint libCall(RTLSYM id, uint a0, uint a1, uint a2, ubyte rty)
{
    const first = args.n;
    args.push(a0); args.push(a64 ? 0 : DI);
    args.push(a1); args.push(a64 ? 1 : SI);
    args.push(a2); args.push(a64 ? 2 : DX);
    CallInfo ci;
    ci.sym = cast(void*)getRtlsym(id);
    ci.reg1 = rty == Ty.none ? noReg : a64 ? 0 : AX; ci.reg2 = noReg;
    const r = emitRaw(Op.call, rty, first, 6, pushCall(ci), Fpinned);
    hasCalls = true;
    invokeSplit();
    clobberMemory();
    return r;
}

// ---------------------------------------------------------------- lvalues

/// Is the lvalue tree e an SSA variable (a promoted local, directly or as *(&local))? Gives its (first) variable.
private bool lvalueVar(elem* e, out uint var)
{
    elem* t = e.Eoper == OPvar ? e : (e.Eoper == OPind && e.E1.Eoper == OPrelconst) ? e.E1 : null;
    if (!t) return false;
    const si = localIndex(t.Vsym);
    if (si == none || !frameObjs[si].state) return false;
    if (frameObjs[si].state == 3)
    {   // a scalar field (a part made of several is not one variable)
        const ti = tinfo(e);
        if (ti.kind != K.int_ && ti.kind != K.flt && ti.kind != K.pair) return false;
        var = fieldVar(si, cast(uint)t.Voffset, ti.kind == K.pair ? Ty.i64 : ti.ty);
        if (var == none) { bail("field"); var = frameObjs[si].var; }
        return true;
    }
    var = frameObjs[si].var + (frameObjs[si].state == 2 && t.Voffset == 8);
    return true;
}

/// Is the lvalue tree e (a part of) a local aggregate held as fields? Gives the aggregate and the offset in it.
private bool fieldsLvalue(elem* e, out uint si, out uint off)
{
    elem* t = e.Eoper == OPvar ? e : (e.Eoper == OPind && e.E1.Eoper == OPrelconst) ? e.E1 : null;
    if (!t) return false;
    si = localIndex(t.Vsym);
    if (si == none || frameObjs[si].state != 3) return false;
    off = cast(uint)t.Voffset;
    return true;
}

/// Is the lvalue e one or two words of an aggregate held as fields, which are not a field of it (floats copied as words)?
private bool wholeOfFields(elem* e, TI ti, out uint si, out uint off, out uint size)
{
    if (!((ti.kind == K.int_ && ti.ty == Ty.i64) || ti.kind == K.pair)) return false;
    if (e.Eoper != OPvar && !(e.Eoper == OPind && e.E1.Eoper == OPrelconst)) return false;
    if (!fieldsLvalue(e, si, off) || !frameObjs[si].hfa) return false;
    size = ti.kind == K.pair ? 16 : 8;
    return true;
}

/// Is the lvalue e (a part of) a local that is held in SSA variables?
private bool ssaLvalue(elem* e)
{
    elem* t = e.Eoper == OPvar ? e : (e.Eoper == OPind && e.E1.Eoper == OPrelconst) ? e.E1 : null;
    if (!t) return false;
    const si = localIndex(t.Vsym);
    return si != none && frameObjs[si].state != 0;
}

private __gshared bool hfaAddrWanted;      // lowerCall: floats returned in registers are wanted as an aggregate in memory

/// The variable of the field of type ty at offset off of the aggregate si, or none
uint fieldVar(uint si, uint off, ubyte ty)
{
    auto fo = &frameObjs[si];
    foreach (k; 0 .. fo.nf)
        if (fields[fo.fld + k].off == off) return fields[fo.fld + k].ty == ty ? fo.var + k : none;
    return none;
}

/// The fields of the aggregate si in the `size` bytes from off: the first and their number
void fieldRange(uint si, uint off, uint size, out uint first, out uint n)
{
    auto fo = &frameObjs[si];
    foreach (k; 0 .. fo.nf)
    {
        const o = fields[fo.fld + k].off;
        if (o < off) continue;
        if (o >= off + size) break;
        if (!n) first = k;
        n++;
    }
}

/// Store the `size` bytes from off of the aggregate si, held as fields, at a
private void fieldsStore(uint si, uint off, uint size, Addr a)
{
    uint first, n;
    fieldRange(si, off, size, first, n);
    const fo = frameObjs[si];
    foreach (k; first .. first + n)
    {
        const f = fields[fo.fld + k];
        store(f.ty, Addr(a.base, a.off + cast(int)(f.off - off)), readVar(fo.var + k, cur));
    }
}

/// The `size` bytes from off of the aggregate si, held as fields, as an aggregate in memory
V fieldsToMemory(uint si, uint off, uint size)
{
    const fa = frameAddr(newTemp(size), 0);
    fieldsStore(si, off, size, Addr(fa, 0));
    V r; r.lo = fa; r.addr = true;
    return r;
}

/// Do the `size` bytes from offa of the aggregate a and from offb of b, both held as fields, have the same fields?
private bool fieldsMatch(uint a, uint offa, uint b, uint offb, uint size)
{
    uint fa, na, fb, nb;
    fieldRange(a, offa, size, fa, na);
    fieldRange(b, offb, size, fb, nb);
    if (na != nb) return false;
    foreach (k; 0 .. na)
    {
        const x = fields[frameObjs[a].fld + fa + k], y = fields[frameObjs[b].fld + fb + k];
        if (x.off - offa != y.off - offb || x.ty != y.ty) return false;
    }
    return true;
}

/// Assign the aggregate that the tree rhs gives to the `size` bytes from off of the aggregate si, held as fields
private V fieldsAssign(uint si, uint off, uint size, elem* rhs, bool unused)
{
    V r;
    while (rhs.Eoper == OPcomma)
    {
        lower(rhs.E1, true);
        if (bailed) return r;
        rhs = rhs.E2;
    }
    uint sj, off2;
    if (fieldsLvalue(rhs, sj, off2) && fieldsMatch(si, off, sj, off2, size))
    {
        uint first, n, first2, n2;
        fieldRange(si, off, size, first, n);
        fieldRange(sj, off2, size, first2, n2);
        uint[fieldsMax] tmp;
        foreach (k; 0 .. n) tmp[k] = readVar(frameObjs[sj].var + first2 + k, cur);
        foreach (k; 0 .. n) writeVar(frameObjs[si].var + first + k, cur, tmp[k]);
    }
    else
    {
        V src;
        const rop = rhs.Eoper;
        if ((rop == OPvar || rop == OPind) && !ssaLvalue(rhs) && !(rhs.Ety & mTYvolatile) && tinfo(rhs).kind != K.agg)
        {   // words in memory: the fields are read from there
            src.lo = joinAddr(lvalueAddr(rhs)); src.addr = true;
        }
        else
        {
            hfaAddrWanted = rop == OPcall || rop == OPucall || rop == OPcallns || rop == OPucallns;
            src = lower(rhs);
            hfaAddrWanted = false;
        }
        if (bailed) return r;
        if (src.addr || src.lo != none)
        {
            if (!src.addr) { src.lo = aggToMemory(src); src.hi = none; src.addr = true; }
            const a = splitAddr(src.lo);
            uint first, n;
            fieldRange(si, off, size, first, n);
            const fo = frameObjs[si];
            foreach (k; first .. first + n)
            {
                const f = fields[fo.fld + k];
                writeVar(fo.var + k, cur, load(f.ty, Addr(a.base, a.off + cast(int)(f.off - off))));
            }
            return src;
        }
    }
    return unused ? r : fieldsToMemory(si, off, size);
}

/// Assign a part of an aggregate held as fields, which the tree rhs is, to the lvalue lhs in memory
private V fieldsToLvalue(elem* lhs, elem* rhs, uint size)
{
    V r;
    uint sj, off2;
    fieldsLvalue(rhs, sj, off2);
    uint first, n;
    fieldRange(sj, off2, size, first, n);
    uint[fieldsMax] tmp;
    foreach (k; 0 .. n) tmp[k] = readVar(frameObjs[sj].var + first + k, cur);
    const dst = lvalueAddr(lhs);
    if (bailed) return r;
    const fo = frameObjs[sj];
    foreach (k; 0 .. n)
    {
        const f = fields[fo.fld + first + k];
        store(f.ty, Addr(dst.base, dst.off + cast(int)(f.off - off2)), tmp[k]);
    }
    r.lo = joinAddr(dst); r.addr = true;
    return r;
}

/// Is the lvalue e, an SSA variable, a part of a variable held in one register? Gives the bit offset and the variable's type.
private bool fieldOf(elem* e, TI ti, out uint sh, out ubyte vty)
{
    elem* t = e.Eoper == OPvar ? e : e.E1;
    auto fo = &frameObjs[localIndex(t.Vsym)];
    if (fo.state != 1 || ti.kind != K.int_ || isFloat(fo.ty)) return false;
    sh = cast(uint)t.Voffset * 8;
    vty = fo.ty;
    return ti.size < fo.size;
}

/// Address of an lvalue tree
private Addr lvalueAddr(elem* e)
{
    {
        uint fsi, foff;
        if (fieldsLvalue(e, fsi, foff)) { bail("address of a variable"); return Addr(konst(Ty.i64, 0), 0); }
    }
    if (e.Eoper == OPvar)
    {
        uint var;
        if (lvalueVar(e, var)) { bail("address of a variable"); return Addr(konst(Ty.i64, 0), 0); }
        return symAddr(e.Vsym, e.Voffset);
    }
    if (e.Eoper == OPind) return splitAddr(val(lower(e.E1).lo));
    if (e.Eoper == OPcomma) { lower(e.E1); return lvalueAddr(e.E2); }
    const ti = tinfo(e);
    if (ti.kind == K.agg) return Addr(aggToMemory(lower(e)), 0);
    bail("lvalue");
    return Addr(konst(Ty.i64, 0), 0);
}

private V readLvalue(elem* e, out Addr addr, out bool isVar)
{
    const ti = tinfo(e);
    V r;
    uint var;
    {
        uint fsi, foff;
        if (ti.kind == K.agg && fieldsLvalue(e, fsi, foff)) return fieldsToMemory(fsi, foff, ti.size);
        uint fsz;
        if (wholeOfFields(e, ti, fsi, foff, fsz))
        {   // floats read as words, where that is not a copy to other floats
            const m = splitAddr(fieldsToMemory(fsi, foff, fsz).lo);
            r.lo = load(Ty.i64, m);
            if (fsz == 16) r.hi = load(Ty.i64, Addr(m.base, m.off + 8));
            return r;
        }
    }
    if (lvalueVar(e, var))
    {
        isVar = true;
        r.lo = readVar(var, cur);
        uint sh; ubyte vty;
        if (fieldOf(e, ti, sh, vty) && sh) r.lo = binop(Op.shr, vty, r.lo, konst(vty, sh));
        if (ti.kind == K.pair || (ti.kind == K.agg && ti.size == 16)) r.hi = readVar(var + 1, cur);
        return r;
    }
    addr = lvalueAddr(e);
    if (bailed) return r;
    const vol = (e.Ety & mTYvolatile) != 0;
    if (vol) clobberMemory();
    final switch (ti.kind)
    {
        case K.int_: case K.flt: r.lo = load(ti.ty, addr); break;
        case K.pair: r.lo = load(Ty.i64, addr); r.hi = load(Ty.i64, Addr(addr.base, addr.off + 8)); break;
        case K.agg: r.lo = joinAddr(addr); r.addr = true; break;
        case K.void_: bail("type of lvalue"); break;
        case K.bad:
            // an aggregate of a size known to what it is assigned to
            if (tybasic(e.Ety) == TYstruct || tybasic(e.Ety) == TYarray) { r.lo = joinAddr(addr); r.addr = true; }
            else bail("type of lvalue");
            break;
    }
    if (vol) clobberMemory();
    return r;
}

private void writeLvalue(elem* e, V v, Addr addr, bool isVar)
{
    const ti = tinfo(e);
    uint var;
    if (isVar && lvalueVar(e, var))
    {
        uint sh; ubyte vty;
        if (fieldOf(e, ti, sh, vty))
        {
            const bits = ti.size * 8;
            ulong mask = ((1UL << bits) - 1) << sh;
            if (vty != Ty.i64) mask |= ~0UL << (8u << vty);     // nothing above the variable
            uint x = ext(Op.zext, vty, val(v.lo), bits);
            if (sh) x = binop(Op.shl, vty, x, konst(vty, sh));
            const keep = vty == Ty.i64 ? ~mask : cast(uint)~mask;
            writeVar(var, cur, binop(Op.or, vty, binop(Op.and, vty, readVar(var, cur), konst(vty, keep)), x));
            return;
        }
        writeVar(var, cur, val(v.lo));
        if (ti.kind == K.pair) writeVar(var + 1, cur, val(v.hi));
        return;
    }
    switch (ti.kind)
    {
        case K.int_: case K.flt: store(ti.ty, addr, val(v.lo)); break;
        case K.pair: store(Ty.i64, addr, val(v.lo)); store(Ty.i64, Addr(addr.base, addr.off + 8), val(v.hi)); break;
        default: bail("type of store"); break;
    }
}

/// Assign the aggregate v of `size` bytes (8 or 16 for a pair) to the variable(s) starting at var
V aggToVar(uint var, V v, uint size)
{
    V r;
    const t1 = varTy[var];
    bool fits(uint x, ubyte t) { return x != none && !isFloat(ins[x].ty) && ins[x].ty >= t; }
    if (!v.addr && v.lo == none) { r.lo = readVar(var, cur); if (size == 16) r.hi = readVar(var + 1, cur); return r; }
    if (!v.addr && !(fits(v.lo, t1) && (size != 16 || fits(v.hi, Ty.i64)))) { v.lo = aggToMemory(v); v.hi = none; v.addr = true; }
    if (v.addr)
    {
        const a = splitAddr(v.lo);
        r.lo = load(t1, a);
        if (size == 16) r.hi = load(Ty.i64, Addr(a.base, a.off + 8));
    }
    else r = v;
    writeVar(var, cur, r.lo);
    if (size == 16) writeVar(var + 1, cur, r.hi); else r.hi = none;
    return r;
}

// ---------------------------------------------------------------- expressions

uint toBool(V v, TI ti)
{
    uint x = v.lo;
    if (x == none) return konst(Ty.i32, 0);
    if (ti.kind == K.pair) return cmpop(Cond.ne, Ty.i64, binop(Op.or, Ty.i64, v.lo, val(v.hi)), konst(Ty.i64, 0));
    if (ti.kind == K.flt) return pure_(Op.fcmp, ti.ty, x, konst(ti.ty, 0), Cond.ne);
    if (ti.kind != K.int_) { bail("condition type"); return konst(Ty.i32, 0); }
    if (ins[x].op == Op.cmp || ins[x].op == Op.fcmp) return x;
    return cmpop(Cond.ne, ti.ty, x, konst(ti.ty, 0));
}

Op binOpOf(uint op, bool uns, bool flt)
{
    switch (op)
    {
        case OPadd: case OPaddass: case OPpostinc: return flt ? Op.fadd : Op.add;
        case OPmin: case OPminass: case OPpostdec: return flt ? Op.fsub : Op.sub;
        case OPmul: case OPmulass: return flt ? Op.fmul : Op.mul;
        case OPdiv: case OPdivass: return flt ? Op.fdiv : uns ? Op.udiv : Op.sdiv;
        case OPmod: case OPmodass: return uns ? Op.umod : Op.smod;
        case OPshl: case OPshlass: return Op.shl;
        case OPshr: case OPshrass: return Op.shr;
        case OPashr: case OPashrass: return Op.sar;
        case OPand: case OPandass: return Op.and;
        case OPor: case OPorass: return Op.or;
        case OPxor: case OPxorass: return Op.xor;
        default: assert(0);
    }
}

/// a op b in the type of tree e
private uint arith(uint eop, elem* e, uint a, uint b)
{
    return arith(eop, tinfo(e), tyuns(e.E1.Ety) || tyuns(e.E2.Ety), a, b);
}

uint arith(uint eop, TI ti, bool uns, uint a, uint b)
{
    const flt = ti.kind == K.flt;
    if (ti.kind != K.int_ && !flt) { bail("arithmetic type"); return a; }
    const op = binOpOf(eop, uns, flt);
    if (flt)
    {
        if (op < Op.fadd || op > Op.fdiv) { bail("floating operator"); return a; }
        return pure_(op, ti.ty, a, b, 0);
    }
    ubyte ty = ti.ty;
    const shift = op == Op.shl || op == Op.shr || op == Op.sar;
    if (ty < Ty.i32 && (op == Op.shr || op == Op.sar || op == Op.sdiv || op == Op.udiv || op == Op.smod || op == Op.umod))
    {   // narrow operands carry garbage in their upper bits: widen first
        const bits = 8u << ty;
        const sx = op == Op.sar || op == Op.sdiv || op == Op.smod;
        a = ext(sx ? Op.sext : Op.zext, Ty.i32, a, bits);
        if (!shift) b = ext(sx ? Op.sext : Op.zext, Ty.i32, b, bits);
        ty = Ty.i32;
    }
    if (shift && isConst(b))
        b = konst(ty, constVal(b) & 0xFF);      // the count may have another type
    return binop(op, ty, a, b);
}

Cond condOf(uint op, bool uns)
{
    switch (op)
    {
        case OPeqeq: return Cond.eq; case OPne: return Cond.ne;
        case OPlt: return uns ? Cond.ult : Cond.lt; case OPle: return uns ? Cond.ule : Cond.le;
        case OPgt: return uns ? Cond.ugt : Cond.gt; case OPge: return uns ? Cond.uge : Cond.ge;
        default: assert(0);
    }
}

private uint lowerCompare(elem* e)
{
    const ti = tinfo(e.E1);
    const a = lower(e.E1), b = lower(e.E2);
    if (bailed) return konst(Ty.i32, 0);
    final switch (ti.kind)
    {
        case K.flt:
            return pure_(Op.fcmp, ti.ty, val(a.lo), val(b.lo), condOf(e.Eoper, false));
        case K.pair:
        {
            if (e.Eoper != OPeqeq && e.Eoper != OPne) { bail("128 bit ordering"); return konst(Ty.i32, 0); }
            const x = binop(Op.or, Ty.i64, binop(Op.xor, Ty.i64, val(a.lo), val(b.lo)), binop(Op.xor, Ty.i64, val(a.hi), val(b.hi)));
            return cmpop(e.Eoper == OPeqeq ? Cond.eq : Cond.ne, Ty.i64, x, konst(Ty.i64, 0));
        }
        case K.int_:
            return cmpop(condOf(e.Eoper, tyuns(e.E1.Ety) || tyuns(e.E2.Ety)), ti.ty, val(a.lo), val(b.lo));
        case K.void_: case K.agg: case K.bad:
            bail("comparison type");
            return konst(Ty.i32, 0);
    }
}

/// Lower a tree as a branch: control continues at t when it is true, at f when false
private void lowerBranch(elem* e, uint t, uint f)
{
    switch (e.Eoper)
    {
        case OPandand: { const mid = newBlock(); lowerBranch(e.E1, mid, f); sealBlock(mid); startBlock(mid); lowerBranch(e.E2, t, f); return; }
        case OPoror: { const mid = newBlock(); lowerBranch(e.E1, t, mid); sealBlock(mid); startBlock(mid); lowerBranch(e.E2, t, f); return; }
        case OPnot: lowerBranch(e.E1, f, t); return;
        case OPbool: lowerBranch(e.E1, t, f); return;
        case OPcomma: lower(e.E1, true); lowerBranch(e.E2, t, f); return;
        default: break;
    }
    uint c;
    if (e.Eoper >= OPle && e.Eoper <= OPne && (e.Eoper == OPle || e.Eoper == OPgt || e.Eoper == OPlt || e.Eoper == OPge || e.Eoper == OPeqeq || e.Eoper == OPne))
        c = lowerCompare(e);
    else
        c = toBool(lower(e), tinfo(e));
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

/// Ends the current block with a branch on c
void branchTo(uint c, uint t, uint f)
{
    endBlock();
    B[cur].term = Term.br; B[cur].cond = c; B[cur].s0 = t; B[cur].s1 = f;
    addEdge(cur, t); addEdge(cur, f);
}

/* A copy (MEMCPY: d = destination, x = source) or a fill (MEMSET8: x = the byte, extended)
 * of n bytes, n not known: the short ones, which a call costs more than they take, are done
 * here, 8 bytes at a time, then 4, then one at a time; the long ones by the library.
 */
private void smallOrCall(RTLSYM id, uint d, uint x, uint n)
{
    enum inlineMax = 64;
    if (kernNoSmallCopy || cast(ulong)(B.n + 12) * nvar > (1 << 24))
    {
        libCall(id, d, x, n, Ty.none);
        return;
    }
    const copy = id == RTLSYM.MEMCPY;
    uint pat = x;
    if (!copy)
    {
        pat = ext(Op.zext, Ty.i64, x, 8);
        pat = binop(Op.mul, Ty.i64, pat, konst(Ty.i64, 0x0101_0101_0101_0101UL));
    }
    void unit(ubyte ty, uint i)
    {
        const da = binop(Op.add, Ty.i64, d, i);
        if (copy)
            store(ty, Addr(da, 0), load(ty, Addr(binop(Op.add, Ty.i64, x, i), 0)));
        else
            store(ty, Addr(da, 0), pat);     // the low bytes of the pattern
    }
    // while (n - i >= size) { unit; i += size; }: gives i after the loop
    uint loop(ubyte ty, uint size, uint start)
    {
        const h = newBlock(), body_ = newBlock(), x2 = newBlock();
        jumpTo(h);
        startBlock(h);
        // the predecessors of a block are listed newest first: the body, then where the loop is entered from
        const first = phiops.n; phiops.push(start); phiops.push(start);
        const i = emitRaw(Op.phi, Ty.i64, first, 2, 0);
        phiNext.setLen(ins.n);
        phiNext[i] = B[h].phiHead; B[h].phiHead = i;
        branchTo(cmpop(Cond.uge, Ty.i64, binop(Op.sub, Ty.i64, n, i), konst(Ty.i64, size)), body_, x2);
        sealBlock(body_); startBlock(body_);
        unit(ty, i);
        const i2 = binop(Op.add, Ty.i64, i, konst(Ty.i64, size));
        jumpTo(h);
        phiops[first] = i2;
        sealBlock(h);
        sealBlock(x2); startBlock(x2);
        return i;
    }
    const big = newBlock(), small = newBlock(), done = newBlock();
    branchTo(cmpop(Cond.ugt, Ty.i64, n, konst(Ty.i64, inlineMax)), big, small);
    sealBlock(big); startBlock(big);
    libCall(id, d, x, n, Ty.none);
    jumpTo(done);
    sealBlock(small); startBlock(small);
    const i8 = loop(Ty.i64, 8, konst(Ty.i64, 0));
    // one unit of 4 bytes
    const four = newBlock(), rest = newBlock();
    const from8 = cur;
    branchTo(cmpop(Cond.uge, Ty.i64, binop(Op.sub, Ty.i64, n, i8), konst(Ty.i64, 4)), four, rest);
    sealBlock(four); startBlock(four);
    unit(Ty.i32, i8);
    const i4 = binop(Op.add, Ty.i64, i8, konst(Ty.i64, 4));
    jumpTo(rest);
    sealBlock(rest); startBlock(rest);
    // the edge from the loop exit was added first, the one from `four` after it
    const im = manualPhi(Ty.i64, rest, i8, i4);
    loop(Ty.i8, 1, im);
    jumpTo(done);
    sealBlock(done); startBlock(done);
}

void jumpTo(uint to) { endBlock(); B[cur].term = Term.jmp; B[cur].s0 = to; addEdge(cur, to); }

/// Narrow integers are passed and returned extended to 32 bits
uint widen(uint v, tym_t ety, ubyte ty)
{
    if (ty >= Ty.i32) return v;
    return ext(tyuns(ety) ? Op.zext : Op.sext, Ty.i32, v, 8u << ty);
}

private bool hasSideEffects(elem* e)
{
    for (;;)
    {
        const op = e.Eoper;
        if (OTleaf(op)) return false;
        if (OTsideff(op) || op == OPind) return true;       // conservatively: a load may see a later store
        if (OTbinary(op) && hasSideEffects(e.E2)) return true;
        e = e.E1;
    }
}

/// Mach-O: the descriptor of the thread local variable whose address e is, as the call (*desc.thunk)(&desc), or null
private Symbol* tlvCall(elem* e)
{
    if (e.Eoper != OPcall || e.E1.Eoper != OPind) return null;
    // the function is the thunk read from the start of the descriptor
    elem* f = e.E1.E1;
    if (f.Eoper == OPind) f = f.E1;
    if (f.Eoper == OPadd && f.E2.Eoper == OPconst && el_tolong(f.E2) == 0) f = f.E1;
    elem* a = e.E2;
    if (f.Eoper != OPrelconst || f.Voffset || a.Eoper != OPrelconst || a.Voffset || a.Vsym !is f.Vsym) return null;
    Symbol* s = f.Vsym;
    if ((s.ty() & mTYLINK) != mTYthread || isStackClass(s.Sclass)) return null;
    return s;
}

private V lowerCall(elem* e)
{
    V r;
    const wantAddr = hfaAddrWanted;
    hfaAddrWanted = false;
    const unary = e.Eoper == OPucall || e.Eoper == OPucallns;
    elem* ef = e.E1;
    const tyf = tybasic(ef.Ety);
    if (!tyfunc(tyf)) { bail("call of a non-function"); return r; }
    Symbol* sf = null;
    if (ef.Eoper == OPvar)
    {
        sf = ef.Vsym;
        if (localIndex(sf) != none || isStackClass(sf.Sclass)) { bail("call through a variable"); return r; }
    }
    else if (ef.Eoper != OPind) { bail("call target"); return r; }

    if (a64 && config.objfmt == OBJ_MACH && !unary)
    {
        if (Symbol* s = tlvCall(e))
        {   // the address of a thread local: its descriptor's thunk is called with the descriptor
            const ps = cast(size_t)cast(void*)s;
            r.lo = emitRaw(Op.tlsaddr, Ty.i64, 0, cast(uint)ps, cast(uint)(cast(ulong)ps >> 32), Fpinned);
            hasCalls = true;
            return r;
        }
    }
    const pbase = paramTmp.n;
    if (!unary)
    {   // the arguments, in the order they are evaluated
        void collect(elem* p)
        {
            while (p.Eoper == OPparam) { collect(p.E1); p = p.E2; }
            CallArg a;
            a.ep = p; a.ety = p.Ety; a.et = p.ET;
            paramTmp.push(a);
        }
        collect(e.E2);
    }
    const np = paramTmp.n - pbase;

    if (sf && strcmp(sf.Sident.ptr, "alloca") == 0) { paramTmp.n = pbase; bail("alloca"); return r; }
    if (sf && sf == tls_get_addr_sym)
    {   // the address of a thread local: the linker expects one fixed instruction sequence
        elem* p = np == 1 ? paramTmp[pbase].ep : null;
        paramTmp.n = pbase;
        if (!p || p.Eoper != OPrelconst || p.Voffset != 0) { bail("__tls_get_addr"); return r; }
        const ps = cast(size_t)cast(void*)p.Vsym;
        r.lo = emitRaw(Op.tlsaddr, Ty.i64, 0, cast(uint)ps, cast(uint)(cast(ulong)ps >> 32), Fpinned);
        hasCalls = true;
        return r;
    }

    CallDesc cd;
    cd.sf = sf; cd.tyf = tyf; cd.unary = unary; cd.wantAddr = wantAddr;
    cd.numParams = e.numParams; cd.hidden = (e.Nflags & NFLhidden) != 0;
    cd.variadic = (e.Eflags & EFLAGS_variadic) != 0;
    cd.indirect = ef.Eoper == OPind; cd.targetElem = sf ? null : ef.E1;
    cd.rty = e.Ety; cd.rt = e.ET; cd.rti = tinfo(e);
    return callCore(cd, pbase);
}

/// A call: what lowerCall() and the direct lowering tell callCore()
struct CallDesc
{
    Symbol* sf;             // the function called, or null
    elem* targetElem;       // else the tree of its address,
    uint target = none;     // or its address
    tym_t tyf;              // the type of the function
    bool unary, wantAddr, hidden, variadic, indirect;
    uint numParams;
    tym_t rty; type* rt; TI rti;    // the result
}

/// An argument of a call: the tree ep, or (ep null) the value pre of the type ety/et
struct CallArg
{
    elem* ep;
    tym_t ety; type* et;
    V pre;
    uint psize, alsize;     // without ep: its size and alignment as a parameter
}

/// The call cd with the arguments paramTmp[pbase .. $], which it takes off
V callCore(ref CallDesc cd, uint pbase)
{
    V r;
    const np = paramTmp.n - pbase;
    Symbol* sf = cd.sf;
    const tyf = cd.tyf;
    const unary = cd.unary;
    const wantAddr = cd.wantAddr;
    // where the arguments go: registers are handed out from the last argument to the first
    const abase = argTmp.n;
    argTmp.setLen(abase + np * 3);          // per argument: reg1, reg2, stack offset
    auto fpr = FuncParamRegs_create(tyf);
    uint numpara = 0;
    int hiddenIdx = -1;
    uint nvariadic = 0;
    if (a64)
    {
        // macOS: the variadic arguments, which come first here, all go on the stack (numParams shares its place with Eflags)
        if (config.exe == EX_OSX64 && cd.numParams && np > cd.numParams - 1) nvariadic = cast(uint)np - (cd.numParams - 1);
        // an aggregate returned in memory has its address passed as the last argument, in x8
        if (cd.hidden) hiddenIdx = cast(int)np - 1;
        /* An aggregate argument the optimizer replaced with a plain value gets its type back
         * from the prototype, as that decides how it is passed
         */
        if (sf && tyfunc(sf.Stype.Tty) && sf.Stype.Tparamtypes && !variadic(sf.Stype))
        {
            auto ptypes = (*sf.Stype.Tparamtypes)[];
            const leftToRight = tyrevfunc(sf.Stype.Tty) != 0;
            foreach (i, ref pt; ptypes.length <= np ? ptypes : null)
            {
                auto ap = &paramTmp[pbase + (leftToRight ? i : ptypes.length - 1 - i)];
                type* t = pt.Ptype;
                if (!ap.et && t && tyaggregate(t.Tty) && !tyaggregate(ap.ety) && _tysize[tybasic(ap.ety)] >= type_size(t))
                {
                    ap.et = t;
                    if (ap.ep) ap.ep.ET = t;
                }
            }
        }
    }
    foreach_reverse (i; 0 .. np)
    {
        auto ap = &paramTmp[pbase + i];
        const ti = ap.ep ? tinfo(ap.ep) : tinfo(ap.ety, ap.et);
        if (ti.kind == K.bad || ti.kind == K.void_) { bail("argument type"); break; }
        reg_t r1, r2;
        if (cast(int)i == hiddenIdx)
        {
            if (ti.kind != K.int_ || unary) { bail("hidden argument"); break; }
            argTmp[abase + i * 3] = 8; argTmp[abase + i * 3 + 1] = NOREG; argTmp[abase + i * 3 + 2] = 0;
            continue;
        }
        uint special = 0;       // how an aggregate that a64RegsOk() turns down is passed
        if (a64 && !a64RegsOk(ap.ety, ap.et))
        {
            uint hn, he;
            if (i < nvariadic) { bail("aggregate argument"); break; }
            if (a64ByRef(ap.ety, ap.et)) special = 0x8100_0000;
            else if (a64HfaMem(ap.ety, ap.et, hn, he)) special = 0x8200_0000 | (hn << 8) | he;
            else { bail("aggregate argument"); break; }
        }
        if (i < nvariadic)
        {
            if (ti.kind == K.agg && !tyaggregate(ap.ety)) { bail("variadic aggregate"); break; }
            numpara = (numpara + 7) & ~7;
            argTmp[abase + i * 3] = NOREG; argTmp[abase + i * 3 + 1] = NOREG; argTmp[abase + i * 3 + 2] = numpara;
            numpara += ti.kind == K.agg ? ti.size : ti.kind == K.pair ? 16 : 8;
            continue;
        }
        if (FuncParamRegs_alloc(cgstate, fpr, ap.et, ap.ety, r1, r2))
        {
            if (r1 >= regLim || (r2 != NOREG && r2 >= regLim)) { bail("argument register"); break; }
            if (a64 && !special && (ti.kind == K.int_ || ti.kind == K.flt) && r2 != NOREG) { bail("argument class"); break; }
            argTmp[abase + i * 3] = r1; argTmp[abase + i * 3 + 1] = r2; argTmp[abase + i * 3 + 2] = special;
            continue;
        }
        if ((special >> 24) == 0x81) { bail("aggregate argument by reference on the stack"); break; }
        if (a64)
        {   // as cdfunc() of the code generator has it
            import dmd.backend.arm.cod1 : holdsAggregate, aarch64StackAggregate;
            uint sz = ap.ep ? cast(uint)paramsize(ap.ep, tyf) : ap.psize;
            if (sz == 0) sz++;
            uint al = ap.ep ? el_alignsize(ap.ep) : ap.alsize;
            if (holdsAggregate(ap.ety, ap.et)) aarch64StackAggregate(ap.et, sz, al);
            if (al > 16) al = 16;
            if (config.exe != EX_OSX64 && al < 8) al = 8;       // only Apple packs them
            numpara = (numpara + (al - 1)) & ~(al - 1);
            // (an aggregate takes exactly its size: what follows it can be nearer than a register's width)
            argTmp[abase + i * 3] = NOREG;
            argTmp[abase + i * 3 + 1] = holdsAggregate(ap.ety, ap.et) ? 0x4000_0000 | sz : NOREG;
            argTmp[abase + i * 3 + 2] = numpara;
            numpara += sz;
            continue;
        }
        const psize = cast(uint)(((ap.ep ? paramsize(ap.ep, tyf) : ap.psize) + 7) & ~7);
        const alignsize = ap.ep ? el_alignsize(ap.ep) : ap.alsize;
        if (alignsize > 16) { bail("argument alignment"); break; }
        if (alignsize > 8) numpara = (numpara + (alignsize - 1)) & ~(alignsize - 1);
        argTmp[abase + i * 3] = NOREG; argTmp[abase + i * 3 + 1] = NOREG; argTmp[abase + i * 3 + 2] = numpara;
        numpara += psize;
    }
    if (bailed) { paramTmp.n = pbase; argTmp.n = abase; return r; }
    if (numpara > maxOutArgs) maxOutArgs = numpara;

    // evaluate; register arguments are collected as (value, register), stack arguments as pending stores
    const rbase = pendTmp.n;        // (value, register) ..., then from sbase (kind, value, offset, size)
    Vec!uint* pend = &pendTmp;
    uint nreg = 0;
    uint hiddenVal = none;          // AArch64: the address the result is written to
    // stack stores are kept apart so that they follow all evaluation
    enum : uint { PSTORE, PCOPY }
    static struct Pend { uint kind, v, off, size; ubyte ty; }
    Pend[16] pstack = void; uint npend = 0;
    foreach (i; 0 .. np)
    {
        elem* ep = paramTmp[pbase + i].ep;
        const ety = paramTmp[pbase + i].ety;
        const ti = ep ? tinfo(ep) : tinfo(ety, paramTmp[pbase + i].et);
        const reg_t r1 = cast(reg_t)argTmp[abase + i * 3], r2 = cast(reg_t)argTmp[abase + i * 3 + 1];
        const off = argTmp[abase + i * 3 + 2];
        if (ep && r1 != NOREG && (off >> 24) == 0x82 && (off & 0xFF) == 4)
        {   // floats held as variables go to their registers as they are
            elem* ea0 = ep.Eoper == OPstrpar ? ep.E1 : ep;
            elem* ea = ea0;
            while (ea.Eoper == OPcomma) ea = ea.E2;
            uint fsi, foff, first, n;
            const hn = (off >> 8) & 0xFF;
            if (fieldsLvalue(ea, fsi, foff))
            {
                fieldRange(fsi, foff, hn * 4, first, n);
                bool same = n == hn;
                if (same) foreach (k; 0 .. n)
                {
                    const f = fields[frameObjs[fsi].fld + first + k];
                    if (f.off != foff + k * 4 || f.ty != Ty.f32) same = false;
                }
                if (same)
                {
                    for (elem* t = ea0; t.Eoper == OPcomma; t = t.E2) { lower(t.E1, true); if (bailed) break; }
                    if (bailed) break;
                    foreach (k; 0 .. hn) { pend.push(readVar(frameObjs[fsi].var + first + k, cur)); pend.push(r1 + k); nreg++; }
                    continue;
                }
            }
        }
        V v = !ep ? paramTmp[pbase + i].pre : ep.Eoper == OPstrpar ? lower(ep.E1) : lower(ep);
        if (bailed) break;
        if (ti.kind == K.agg && !v.addr && v.lo == none && ti.size) { bail("aggregate argument"); break; }
        if (r1 != NOREG && (off & 0x8000_0000))
        {
            Addr src;
            if (ti.kind == K.agg) src = splitAddr(aggToMemory(v));
            else
            {   // the aggregate as a value of another type
                src = Addr(frameAddr(newTemp(16), 0), 0);
                store(ti.ty, src, val(v.lo));
                if (ti.kind == K.pair) store(Ty.i64, Addr(src.base, 8), val(v.hi));
            }
            if ((off >> 24) == 0x81)
            {   // the address of a copy
                const t = frameAddr(newTemp((ti.size + 7) & ~7, 16), 0);
                aggCopy(t, joinAddr(src), ti.size);
                pend.push(t); pend.push(r1); nreg++;
            }
            else
            {   // its floating point members in consecutive registers
                const hn = (off >> 8) & 0xFF, he = off & 0xFF;
                foreach (k; 0 .. hn)
                {
                    pend.push(load(he == 4 ? Ty.f32 : Ty.f64, Addr(src.base, src.off + cast(int)(k * he))));
                    pend.push(r1 + k); nreg++;
                }
            }
        }
        else if (r1 != NOREG)
        {
            final switch (ti.kind)
            {
                case K.int_:
                    pend.push(widen(val(v.lo), ety, ti.ty)); pend.push(r1); nreg++;
                    if (cast(int)i == hiddenIdx) hiddenVal = pend.p[pend.n - 2];
                    break;
                case K.flt: pend.push(val(v.lo)); pend.push(r1); nreg++; break;
                case K.pair:
                    if (r2 == NOREG) { bail("pair in one register"); break; }
                    pend.push(val(v.lo)); pend.push(r1); pend.push(val(v.hi)); pend.push(r2); nreg += 2;
                    break;
                case K.agg:
                {
                    const p = aggToRegs(v, ti.size, r1, r2);
                    pend.push(val(p.lo)); pend.push(r1); nreg++;
                    if (r2 != NOREG) { pend.push(val(p.hi)); pend.push(r2); nreg++; }
                    break;
                }
                case K.void_: case K.bad: assert(0);
            }
        }
        else
        {
            if (npend + 2 > pstack.length) { bail("many stack arguments"); break; }
            const slot1 = argTmp[abase + i * 3 + 1];
            const exact = (a64 && slot1 != NOREG && (slot1 & 0x4000_0000)) ? slot1 & 0xFFFF : 0;
            if (exact && ti.kind != K.agg && exact != ti.size && (ti.kind == K.int_ || ti.kind == K.flt || ti.kind == K.pair))
            {   // held as a value wider than the aggregate: only its bytes go to the stack
                static bool pow2(uint n) { return n == 1 || n == 2 || n == 4 || n == 8; }
                if (ti.kind == K.pair && exact > 8 && pow2(exact - 8))
                {
                    pstack[npend++] = Pend(PSTORE, val(v.lo), off, 0, Ty.i64);
                    pstack[npend++] = Pend(PSTORE, val(v.hi), off + 8, 0, ityOfSize(exact - 8));
                }
                else if (ti.kind == K.int_ && pow2(exact) && exact < ti.size)
                    pstack[npend++] = Pend(PSTORE, val(v.lo), off, 0, ityOfSize(exact));
                else
                {
                    V t;
                    t.lo = val(v.lo);
                    if (ti.kind == K.pair) t.hi = val(v.hi);
                    pstack[npend++] = Pend(PCOPY, aggToMemory(t), off, exact, Ty.none);
                }
                continue;
            }
            final switch (ti.kind)
            {
                case K.int_:
                    // AArch64: an argument takes the stack space of its type
                    if (a64) pstack[npend++] = Pend(PSTORE, val(v.lo), off, 0, ti.ty);
                    else pstack[npend++] = Pend(PSTORE, widen(val(v.lo), ety, ti.ty), off, 0, Ty.i64);
                    break;
                case K.flt: pstack[npend++] = Pend(PSTORE, val(v.lo), off, 0, ti.ty); break;
                case K.pair:
                    pstack[npend++] = Pend(PSTORE, val(v.lo), off, 0, Ty.i64);
                    pstack[npend++] = Pend(PSTORE, val(v.hi), off + 8, 0, Ty.i64);
                    break;
                case K.agg:
                {
                    if (ti.size == 0) break;
                    uint src = aggToMemory(v);
                    bool later = false;
                    // (values made before the call are its own copies)
                    foreach (j; i + 1 .. np) if (paramTmp[pbase + j].ep && hasSideEffects(paramTmp[pbase + j].ep)) later = true;
                    if (later || cd.indirect || !ep)
                    {   // what follows may change the source: take a copy now
                        const t = frameAddr(newTemp((ti.size + 7) & ~7), 0);
                        aggCopy(t, src, ti.size);
                        src = t;
                    }
                    pstack[npend++] = Pend(PCOPY, src, off, ti.size, Ty.none);
                    break;
                }
                case K.void_: case K.bad: assert(0);
            }
        }
        if (bailed) break;
    }
    paramTmp.n = pbase; argTmp.n = abase;
    if (bailed) { pendTmp.n = rbase; return r; }

    CallInfo ci;
    ci.sym = cast(void*)sf;
    if (!sf) ci.target = cd.targetElem ? val(lower(cd.targetElem).lo) : val(cd.target);
    if (bailed) { pendTmp.n = rbase; return r; }

    foreach (k; 0 .. npend)
    {
        const p = &pstack[k];
        if (p.kind == PSTORE) store(p.ty, Addr(frameAddr(outObj, 0), cast(int)p.off), p.v);
        else aggCopy(frameAddr(outObj, cast(int)p.off), p.v, p.size);
    }

    const first = args.n;
    uint nxmm = 0;
    foreach (k; 0 .. nreg)
    {
        args.push(pendTmp[rbase + 2 * k]); args.push(pendTmp[rbase + 2 * k + 1]);
        if (pendTmp[rbase + 2 * k + 1] >= fpBase) nxmm++;
    }
    pendTmp.n = rbase;
    ci.variadic = !a64 && cd.variadic;
    ci.nxmm = cast(ubyte)nxmm;

    // the result
    const ti = cd.rti;
    reg_t q1 = NOREG, q2 = NOREG;
    if (ti.kind == K.bad) { bail("result type"); return r; }
    if (hiddenVal != none)
    {   // the callee need not return the address
        if (ti.kind != K.agg && ti.kind != K.int_ && ti.kind != K.void_) { bail("result type"); return r; }
        ci.reg1 = ci.reg2 = noReg;
        emitRaw(Op.call, Ty.none, first, nreg * 2, pushCall(ci), Fpinned);
        hasCalls = true;
        if (ti.kind != K.void_) { r.lo = hiddenVal; r.addr = ti.kind == K.agg; }
        invokeSplit();
        clobberMemory();
        return r;
    }
    if (ti.kind != K.void_)
    {
        if (!a64) allocretregs(cgstate, cd.rty, cd.rt, tyf, q1, q2);
        else if (!a64RetRegs(cd.rty, cd.rt, tyf, q1, q2))
        {
            uint hn, he;
            if (!a64HfaMem(cd.rty, cd.rt, hn, he)) { bail("aggregate result"); return r; }
            // floating point registers, which the call stores to a temporary
            ci.reg1 = ci.reg2 = noReg;
            ci.hfaN = cast(ubyte)hn; ci.hfaEsz = cast(ubyte)he;
            ci.hfaObj = newTemp(ti.kind == K.agg ? (ti.size + 7) & ~7 : 16);
            const fa = frameAddr(ci.hfaObj, 0);     // made before the call, so that the temporary is known to be used
            emitRaw(Op.call, Ty.none, first, nreg * 2, pushCall(ci), Fpinned);
            hasCalls = true;
            invokeSplit();
            clobberMemory();
            if (ti.kind == K.agg || (wantAddr && ti.kind != K.void_)) { r.lo = fa; r.addr = true; }
            else
            {   // the aggregate as a value of another type
                r.lo = load(ti.ty, Addr(fa, 0));
                if (ti.kind == K.pair) r.hi = load(Ty.i64, Addr(fa, 8));
            }
            return r;
        }
        if ((q1 != NOREG && q1 >= regLim) || (q2 != NOREG && q2 >= regLim)) { bail("result register"); return r; }
        if (a64 && (ti.kind == K.int_ || ti.kind == K.flt) && q2 != NOREG) { bail("result class"); return r; }
        if (q1 == NOREG && !(ti.kind == K.agg && ti.size == 0)) { bail("result in memory"); return r; }
    }
    ci.reg1 = q1 == NOREG ? noReg : cast(ubyte)q1;
    ci.reg2 = q2 == NOREG ? noReg : cast(ubyte)q2;
    ubyte rty(reg_t q, uint n) { return q >= fpBase ? (n == 4 ? Ty.f32 : Ty.f64) : Ty.i64; }
    ubyte ty1 = Ty.none;
    final switch (ti.kind)
    {
        case K.void_: break;
        case K.int_: case K.flt: ty1 = ti.ty; break;
        case K.pair: ty1 = Ty.i64; break;
        case K.agg: if (q1 != NOREG) ty1 = rty(q1, ti.size < 8 ? ti.size : 8); break;
        case K.bad: assert(0);
    }
    /* Darwin: the sine and the cosine of one value in straight-line code come from one call of
     * __sincos_stret, and those of a constant are folded, as pairSinCos() of the optimizer has it
     */
    bool scDbl;
    const sck = (kernSinCos && sf && nreg == 1 && ti.kind == K.flt && q1 == fpBase && q2 == NOREG &&
                 ins[args[first]].ty == ti.ty) ? sinCosSymKind(sf, ti.size, scDbl) : 0;
    if (sck)
    {
        const av = args[first];
        if (ins[av].op == Op.konst)
        {
            double x, y;
            if (scDbl) { ulong u = ins[av].a | (cast(ulong)ins[av].b << 32); x = *cast(double*)&u; }
            else { uint u = ins[av].a; x = *cast(float*)&u; }
            if (sinCosFoldValue(x, sck == 2, y))
            {
                args.n = first;
                float yf = cast(float)y;
                r.lo = konst(ti.ty, scDbl ? *cast(ulong*)&y : *cast(uint*)&yf);
                return r;
            }
        }
        foreach (ref g; scTab[0 .. scN])
        {
            if (g.arg != av || g.kind == sck || !g.kind || ins[g.call].ty != ti.ty) continue;
            // the code from that call to here is straight-line
            uint x = g.blk;
            for (uint n = 0; x != cur && n < 16; n++)
            {
                if (B[x].term == Term.inv) x = swsucc[B[x].s0];
                else if (B[x].term == Term.jmp) x = B[x].s0;
                else break;
                // (a block with that one way in)
                if (!B[x].sealed || B[x].predHead == none || edges[B[x].predHead].next != none) { x = none; break; }
            }
            if (x != cur) continue;
            /* __sincos_stret gives the sine in the first register and the cosine in the
             * second. The earlier call keeps its value, which can already be in use (not
             * only through g.res), so its result register is the one of its function, and
             * this call's value is the other one.
             */
            auto gc = &calls[ins[g.call].c];
            gc.sym = cast(void*)sinCosStret(scDbl);
            gc.reg1 = cast(ubyte)(g.kind == 1 ? fpBase : fpBase + 1);
            gc.reg2 = cast(ubyte)(g.kind == 1 ? fpBase + 1 : fpBase);
            ins[g.hi] = Ins(Op.callhi, ti.ty, Fpinned, g.call, 0, gc.reg2);
            g.kind = 0;
            args.n = first;
            r.lo = g.hi;
            return r;
        }
    }
    const c = emitRaw(Op.call, ty1, first, nreg * 2, pushCall(ci), Fpinned);
    hasCalls = true;
    if (ty1 != Ty.none) r.lo = c;
    if (sck)
    {   // room for the second result, and the value as one that can become it
        if (scN == scTab.length) scN = 0;
        auto g = &scTab[scN++];
        g.arg = args[first]; g.call = c; g.kind = cast(ubyte)sck; g.blk = cur;
        g.hi = emitRaw(Op.nop, Ty.none, 0, 0, 0);
        g.res = emitRaw(Op.copy, ti.ty, c, 0, 0);
        scLate.push(ScLate(c, cast(ubyte)sck, scDbl));
        r.lo = g.res;
    }
    if (q2 != NOREG)
        r.hi = emitRaw(Op.callhi, ti.kind == K.agg ? rty(q2, ti.size - 8) : Ty.i64, c, 0, q2, Fpinned);
    if (ti.kind == K.agg && q1 == NOREG)
    {   // nothing is returned for an empty aggregate
        r.lo = frameAddr(newTemp(8), 0); r.addr = true;
    }
    invokeSplit();
    if (!sck) clobberMemory();      // (the sine and the cosine write no memory: what was loaded before is still there)
    if (sf && (sf.Sflags & SFLexit) && !ehHandlers.n && !bailed)
    {   // the call does not return: what follows is not reached
        if (cast(ulong)B.n * nvar > (1 << 24)) { bail("too many variables"); return r; }
        const nb = newBlock();
        endBlock();
        B[cur].term = Term.exit;
        B[nb].ghost = cur;
        sealBlock(nb); startBlock(nb);
    }
    return r;
}

private V lowerMemOp(elem* e)
{
    V r;
    elem* p = e.E2;
    if (p.Eoper != OPparam) { bail("memory operation"); return r; }
    if (e.Eoper == OPmemset)
    {
        // (s OPmemset (numbytes OPparam value))
        const tv = tinfo(p.E2);
        if (tv.kind != K.int_ && tv.kind != K.flt) { bail("memset of wide values"); return r; }
        if (tv.size != 1)
        {   // count elements of 2, 4 or 8 bytes: a loop
            const tn = tinfo(p.E1);
            if (tn.kind != K.int_ || tn.size < 4) { bail("memset count"); return r; }
            const s = val(lower(e.E1).lo);
            uint n = val(lower(p.E1).lo);
            const v = val(lower(p.E2).lo);
            if (bailed) return r;
            if (tn.size == 4) n = ext(Op.zext, Ty.i64, n, 32);
            if (isConst(n) && constVal(n) * tv.size <= inlineCopyMax)
            {
                const a = splitAddr(s);
                foreach (k; 0 .. cast(uint)constVal(n)) store(tv.ty, Addr(a.base, a.off + cast(int)(k * tv.size)), v);
                r.lo = s;
                return r;
            }
            if (cast(ulong)(B.n + 3) * nvar > (1 << 24)) { bail("too many variables"); return r; }
            const h = newBlock(), body_ = newBlock(), x = newBlock();
            const zero = konst(Ty.i64, 0);
            jumpTo(h);
            startBlock(h);
            // the predecessors of a block are listed newest first: the body, then where the loop is entered from
            const first = phiops.n; phiops.push(zero); phiops.push(zero);
            const i = emitRaw(Op.phi, Ty.i64, first, 2, 0);
            phiNext.setLen(ins.n);
            phiNext[i] = B[h].phiHead; B[h].phiHead = i;
            const c = cmpop(Cond.ult, Ty.i64, i, n);
            endBlock();
            B[cur].term = Term.br; B[cur].cond = c; B[cur].s0 = body_; B[cur].s1 = x;
            addEdge(cur, body_); addEdge(cur, x);
            sealBlock(body_); startBlock(body_);
            uint sh = 0; while ((1u << sh) < tv.size) sh++;
            const ad = binop(Op.add, Ty.i64, s, binop(Op.shl, Ty.i64, i, konst(Ty.i64, sh)));
            store(tv.ty, Addr(ad, 0), v);
            const i2 = binop(Op.add, Ty.i64, i, konst(Ty.i64, 1));
            jumpTo(h);
            phiops[first] = i2;
            sealBlock(h);
            sealBlock(x); startBlock(x);
            r.lo = s;
            return r;
        }
        const s = val(lower(e.E1).lo);
        const n = val(lower(p.E1).lo);
        const v = val(lower(p.E2).lo);
        if (bailed) return r;
        if (isConst(n) && isConst(v) && constVal(n) <= inlineCopyMax)
        {
            ulong pat = constVal(v) & 0xFF; pat *= 0x0101_0101_0101_0101UL;
            const a = splitAddr(s);
            uint o = 0; const cnt = cast(uint)constVal(n);
            for (; o + 8 <= cnt; o += 8) store(Ty.i64, Addr(a.base, a.off + o), konst(Ty.i64, pat));
            for (; o + 4 <= cnt; o += 4) store(Ty.i32, Addr(a.base, a.off + o), konst(Ty.i32, pat));
            for (; o + 2 <= cnt; o += 2) store(Ty.i16, Addr(a.base, a.off + o), konst(Ty.i16, pat));
            for (; o < cnt; o++) store(Ty.i8, Addr(a.base, a.off + o), konst(Ty.i8, pat));
        }
        else
            smallOrCall(RTLSYM.MEMSET8, s, ext(Op.zext, Ty.i32, v, 8), ext(Op.zext, Ty.i64, n, tysize(p.E1.Ety) * 8));
        r.lo = s;
        return r;
    }
    // (s1 OPmemcpy/OPmemcmp (s2 OPparam n))
    const s1 = val(lower(e.E1).lo);
    const s2 = val(lower(p.E1).lo);
    const n = val(lower(p.E2).lo);
    if (bailed) return r;
    if (e.Eoper == OPmemcpy)
    {
        if (isConst(n) && constVal(n) <= inlineCopyMax) aggCopy(s1, s2, cast(uint)constVal(n));
        else smallOrCall(RTLSYM.MEMCPY, s1, s2, ext(Op.zext, Ty.i64, n, tysize(p.E2.Ety) * 8));
        r.lo = s1;
    }
    else
        r.lo = libCall(RTLSYM.MEMCMP, s1, s2, ext(Op.zext, Ty.i64, n, tysize(p.E2.Ety) * 8), Ty.i32);
    return r;
}

private V lower(elem* e, bool unused = false)
{
    V r;
    if (bailed) return r;
    if (dbgLines) setLine(e.Esrcpos);
    const op = e.Eoper;
    switch (op)
    {
    case OPconst:
    {
        const ti = tinfo(e);
        final switch (ti.kind)
        {
            case K.int_: r.lo = konst(ti.ty, cast(ulong)e.Vllong); break;
            case K.flt: r.lo = konst(ti.ty, ti.ty == Ty.f32 ? *cast(uint*)&e.Vfloat : *cast(ulong*)&e.Vdouble); break;
            case K.pair: r.lo = konst(Ty.i64, e.EV.Vullong2[0]); r.hi = konst(Ty.i64, e.EV.Vullong2[1]); break;
            case K.void_: break;
            case K.agg: case K.bad: bail("constant type"); break;
        }
        return r;
    }
    case OPnullptr: r.lo = konst(Ty.i64, 0); return r;
    case OPstring:
    {
        // make it an OPrelconst of the string's symbol, in place
        elem* ex = el_convstring(el_copytree(e));
        if (ex.Eoper != OPrelconst) { el_free(ex); bail("string"); return r; }
        import dmd.backend.mem : mem_free;
        mem_free(e.Vstring);
        e.Vstring = null;
        e.Eoper = OPrelconst;
        e.Vsym = ex.Vsym;
        e.Voffset = ex.Voffset;
        el_free(ex);
        goto case OPrelconst;
    }
    case OPrelconst: r.lo = symValue(e.Vsym, e.Voffset); return r;
    case OPframeptr:
        // what the nested functions take the offsets (Soffset) of this function's variables from
        if (frameAnchor == none) frameAnchor = newTemp(0);
        r.lo = frameAddr(frameAnchor, 0);
        return r;
    case OPvar:
        if (tyfunc(tybasic(e.Ety))) { r.lo = symValue(e.Vsym, e.Voffset); return r; }
        if (e.Vsym.Sclass == SC.pseudo)
        {
            const ti = tinfo(e);
            const v = e.Vsym.Sreglsw == 0 ? ehA : e.Vsym.Sreglsw == (a64 ? 1 : 2) ? ehD : none;
            if (v == none || ti.kind != K.int_ || ti.ty != ins[v].ty || e.Voffset) { bail("pseudo register"); return r; }
            r.lo = v;
            return r;
        }
        goto case OPind;
    case OPind:
    {
        Addr a; bool isVar;
        return readLvalue(e, a, isVar);
    }
    case OPaddr:
    {
        elem* e1 = e.E1;
        if (e1.Eoper == OPind) return lower(e1.E1);
        r.lo = joinAddr(lvalueAddr(e1));
        return r;
    }
    case OPeq:
    {
        elem* lhs = e.E1;
        auto ti = tinfo(e);
        if (ti.kind == K.void_ || ti.kind == K.bad) ti = tinfo(lhs);
        if (ti.kind == K.agg && (lhs.Eoper == OPvar || lhs.Eoper == OPind))
        {
            uint fsi, foff;
            if (fieldsLvalue(lhs, fsi, foff)) return fieldsAssign(fsi, foff, ti.size, e.E2, unused);
            if (fieldsLvalue(e.E2, fsi, foff)) return fieldsToLvalue(lhs, e.E2, ti.size);
            V src = lower(e.E2);
            if (bailed) return r;
            uint avar;
            if (lvalueVar(lhs, avar)) return aggToVar(avar, src, ti.size);
            const dst = joinAddr(lvalueAddr(lhs));
            if (bailed) return r;
            if (src.addr || src.lo != none) aggStore(dst, src, ti.size);
            r.lo = dst; r.addr = true;
            return r;
        }
        if (ti.kind == K.agg || ti.kind == K.bad || ti.kind == K.void_) { bail("assignment type"); return r; }
        if (lhs.Eoper != OPvar && lhs.Eoper != OPind) { bail("assignment target"); return r; }
        {   // floats copied as one or two words
            uint fsi, foff, fsz;
            if (wholeOfFields(lhs, ti, fsi, foff, fsz))
            {
                fieldsAssign(fsi, foff, fsz, e.E2, true);
                if (bailed || unused) return r;
                Addr a0; bool v0;
                return readLvalue(lhs, a0, v0);
            }
            if (wholeOfFields(e.E2, tinfo(e.E2), fsi, foff, fsz) && fsz == ti.size && !ssaLvalue(lhs) && !(lhs.Ety & mTYvolatile))
            {
                fieldsToLvalue(lhs, e.E2, fsz);
                if (bailed || unused) return r;
                return lower(e.E2);
            }
        }
        V v = lower(e.E2);
        if (bailed) return r;
        uint var;
        if (lvalueVar(lhs, var)) { writeLvalue(lhs, v, Addr(), true); return v; }
        const a = lvalueAddr(lhs);
        if (bailed) return r;
        const n0 = ins.n;
        writeLvalue(lhs, v, a, false);
        if (lhs.Ety & mTYvolatile)
        {
            foreach (k; n0 .. ins.n) if (ins[k].op == Op.store) ins[k].fl |= Fvolatile;
            clobberMemory();
        }
        return v;
    }
    case OPaddass: case OPminass: case OPmulass: case OPdivass: case OPmodass: case OPshrass: case OPshlass:
    case OPandass: case OPxorass: case OPorass: case OPashrass: case OPpostinc: case OPpostdec:
    {
        elem* lhs = e.E1;
        const ti = tinfo(e);
        if ((ti.kind != K.int_ && ti.kind != K.flt) || (lhs.Eoper != OPvar && lhs.Eoper != OPind)) { bail("op-assignment"); return r; }
        V rhs = lower(e.E2);
        if (bailed) return r;
        Addr a; bool isVar;
        V old = readLvalue(lhs, a, isVar);
        if (bailed) return r;
        V nw;
        const tl = tinfo(lhs);
        if (tl.kind == K.int_ && ti.kind == K.int_ && tl.size < ti.size)
        {
            /* A narrow lvalue under a shift of its promoted type: the shift is in the
             * lvalue's width, and the bits from the left are those of the operator
             */
            if (op != OPshlass && op != OPshrass && op != OPashrass) { bail("op-assignment types"); return r; }
            nw.lo = arith(op, tl, tyuns(lhs.Ety) != 0, val(old.lo), val(rhs.lo));
            writeLvalue(lhs, nw, a, isVar);
            nw.lo = ext(tyuns(lhs.Ety) ? Op.zext : Op.sext, ti.ty, nw.lo, tl.size * 8);
            return nw;
        }
        if (tl.kind != ti.kind || tl.size != ti.size) { bail("op-assignment types"); return r; }
        nw.lo = arith(op, e, val(old.lo), val(rhs.lo));
        writeLvalue(lhs, nw, a, isVar);
        return (op == OPpostinc || op == OPpostdec) ? old : nw;
    }
    case OPnegass:
    {
        const ti = tinfo(e);
        if ((ti.kind != K.int_ && ti.kind != K.flt) || (e.E1.Eoper != OPvar && e.E1.Eoper != OPind)) { bail("negass"); return r; }
        Addr a; bool isVar; V old = readLvalue(e.E1, a, isVar);
        if (bailed) return r;
        V nw; nw.lo = pure_(ti.kind == K.flt ? Op.fneg : Op.neg, ti.ty, val(old.lo), 0, 0);
        writeLvalue(e.E1, nw, a, isVar);
        return nw;
    }
    case OPstreq:
    {
        auto ti = tinfo(e);
        // the type of the assignment may be other than that of the aggregate copied
        if (ti.kind != K.agg && e.ET && tyaggregate(e.ET.Tty)) ti = TI(K.agg, Ty.i64, cast(uint)type_size(e.ET));
        if (ti.kind != K.agg) ti = tinfo(e.E1);
        if (ti.kind != K.agg) { bail("streq type"); return r; }
        {
            uint fsi, foff;
            if (fieldsLvalue(e.E1, fsi, foff)) return fieldsAssign(fsi, foff, ti.size, e.E2, unused);
            if (fieldsLvalue(e.E2, fsi, foff)) return fieldsToLvalue(e.E1, e.E2, ti.size);
        }
        V src = lower(e.E2);
        if (bailed) return r;
        uint avar;
        if (lvalueVar(e.E1, avar)) return aggToVar(avar, src, ti.size);
        const dst = joinAddr(lvalueAddr(e.E1));
        if (bailed) return r;
        if (src.addr || src.lo != none) aggStore(dst, src, ti.size);
        r.lo = dst; r.addr = true;
        return r;
    }
    case OPadd: case OPmin: case OPmul: case OPdiv: case OPmod: case OPshr: case OPshl: case OPand: case OPxor: case OPor: case OPashr:
    {
        const a = lower(e.E1), b = lower(e.E2);
        if (bailed) return r;
        r.lo = arith(op, e, val(a.lo), val(b.lo));
        return r;
    }
    case OPle: case OPgt: case OPlt: case OPge: case OPeqeq: case OPne:
        r.lo = lowerCompare(e);
        return r;
    case OPnot: r.lo = notBool(toBool(lower(e.E1), tinfo(e.E1))); return r;
    case OPbool: r.lo = toBool(lower(e.E1), tinfo(e.E1)); return r;
    case OPcom:
    {
        const ti = tinfo(e);
        if (ti.kind != K.int_) { bail("complement type"); return r; }
        const a = val(lower(e.E1).lo);
        r.lo = isConst(a) ? konst(ti.ty, ~constVal(a)) : pure_(Op.not_, ti.ty, a, 0, 0);
        return r;
    }
    case OPneg:
    {
        const ti = tinfo(e);
        const a = val(lower(e.E1).lo);
        if (ti.kind == K.flt) r.lo = pure_(Op.fneg, ti.ty, a, 0, 0);
        else if (ti.kind == K.int_) r.lo = isConst(a) ? konst(ti.ty, 0 - constVal(a)) : pure_(Op.neg, ti.ty, a, 0, 0);
        else bail("negation type");
        return r;
    }
    case OPuadd: return lower(e.E1);
    case OPabs: case OPsqrt:
    {
        const ti = tinfo(e);
        if (ti.kind != K.flt) { bail("abs/sqrt type"); return r; }
        r.lo = pure_(op == OPabs ? Op.fabs : Op.fsqrt, ti.ty, val(lower(e.E1).lo), 0, 0);
        return r;
    }
    case OPs8_16: case OPs16_32: case OPs32_64:
        r.lo = ext(Op.sext, tinfo(e).ty, val(lower(e.E1).lo), tysize(e.E1.Ety) * 8); return r;
    case OPu8_16: case OPu16_32: case OPu32_64:
        r.lo = ext(Op.zext, tinfo(e).ty, val(lower(e.E1).lo), tysize(e.E1.Ety) * 8); return r;
    case OP32_16: case OP16_8: case OP64_32:
    {
        const a = val(lower(e.E1).lo);
        r.lo = isConst(a) ? konst(tinfo(e).ty, constVal(a)) : a;    // consumers use their own width
        return r;
    }
    case OPu64_128: r.lo = val(lower(e.E1).lo); r.hi = konst(Ty.i64, 0); return r;
    case OPs64_128: r.lo = val(lower(e.E1).lo); r.hi = binop(Op.sar, Ty.i64, r.lo, konst(Ty.i64, 63)); return r;
    case OP128_64:
        if (tinfo(e.E1).kind != K.pair) { bail("128_64 operand"); return r; }
        r.lo = val(lower(e.E1).lo); return r;
    case OPmsw:
    {
        if (tinfo(e.E1).kind != K.pair) { bail("msw operand"); return r; }
        r.lo = val(lower(e.E1).hi);
        return r;
    }
    case OPpair: case OPrpair:
    {
        if (tinfo(e).kind == K.agg && tinfo(e.E1).kind == K.flt && tinfo(e.E2).kind == K.flt && tysize(e.E1.Ety) == 8)
        {   // an aggregate in two floating point registers
            const x = val(lower(e.E1).lo), y = val(lower(e.E2).lo);
            if (op == OPpair) { r.lo = x; r.hi = y; } else { r.hi = x; r.lo = y; }
            return r;
        }
        if (tinfo(e).kind != K.pair || tinfo(e.E1).kind != K.int_ || tinfo(e.E2).kind != K.int_ ||
            tysize(e.E1.Ety) != 8 || tysize(e.E2.Ety) != 8) { bail("pair type"); return r; }
        const a = val(lower(e.E1).lo), b = val(lower(e.E2).lo);
        if (op == OPpair) { r.lo = a; r.hi = b; } else { r.hi = a; r.lo = b; }
        return r;
    }
    case OPd_f: case OPf_d:
    {
        const ti = tinfo(e);
        if (ti.kind != K.flt || tinfo(e.E1).kind != K.flt) { bail("float conversion"); return r; }
        const a = val(lower(e.E1).lo);
        const ai = &ins[a];
        /* An integer of at most 32 bits is exact as a double, so its conversion to float by
         * way of double rounds once, as the direct conversion does
         */
        if (op == OPd_f && ai.op == Op.i2f && ai.ty == Ty.f64 && ti.ty == Ty.f32 &&
            (ai.c == 32 || (ins[ai.a].op == Op.zext || ins[ai.a].op == Op.sext) && ins[ai.a].c <= 32))
            r.lo = pure_(Op.i2f, Ty.f32, ai.a, 0, ai.c);
        else
            r.lo = pure_(Op.cvtff, ti.ty, a, 0, 0);
        return r;
    }
    case OPs32_d: case OPs64_d: case OPu32_d: case OPu64_d:
    {
        const ti = tinfo(e);
        if (ti.kind != K.flt || tinfo(e.E1).kind != K.int_) { bail("int to float"); return r; }
        uint a = val(lower(e.E1).lo);
        if (op == OPu64_d) r.lo = pure_(Op.u2f, ti.ty, a, 0, 0);
        else
        {
            if (op == OPu32_d) a = ext(Op.zext, Ty.i64, a, 32);
            r.lo = pure_(Op.i2f, ti.ty, a, 0, op == OPs32_d ? 32 : 64);
        }
        return r;
    }
    case OPd_s32: case OPd_s64: case OPd_u32: case OPd_u64: case OPd_s16: case OPd_u16:
    {
        const t1 = tinfo(e.E1);
        if (t1.kind != K.flt || tinfo(e).kind != K.int_) { bail("float to int"); return r; }
        uint a = val(lower(e.E1).lo);
        bool isf = t1.ty == Ty.f32;
        // a float widened to double converts to the same integer as the float
        if (!isf && ins[a].op == Op.cvtff && ins[ins[a].a].ty == Ty.f32)
        {
            a = ins[a].a;
            isf = true;
        }
        if (op == OPd_u64) r.lo = pure_(Op.f2u, Ty.i64, a, 0, isf);
        // 16 bits: converted to 32 bits, of which the consumers use the low ones
        else r.lo = pure_(Op.f2i, op == OPd_s32 || op == OPd_s16 || op == OPd_u16 ? Ty.i32 : Ty.i64, a, 0, isf);
        return r;
    }
    case OPbsf: case OPbsr:
    {
        const t1 = tinfo(e.E1);
        if (t1.kind != K.int_) { bail("bit scan type"); return r; }
        uint a = val(lower(e.E1).lo);
        ubyte ty = t1.ty;
        if (ty < Ty.i32) { a = ext(Op.zext, Ty.i32, a, 8u << ty); ty = Ty.i32; }
        r.lo = pure_(op == OPbsf ? Op.bsf : Op.bsr, ty, a, 0, 0);
        return r;
    }
    case OPbswap:
    {
        const ti = tinfo(e);
        if (ti.kind != K.int_ || ti.ty < Ty.i32) { bail("bswap type"); return r; }
        r.lo = pure_(Op.bswap, ti.ty, val(lower(e.E1).lo), 0, 0);
        return r;
    }
    case OProl: case OPror:
    {
        const ti = tinfo(e);
        if (ti.kind != K.int_ || ti.ty < Ty.i32) { bail("rotate type"); return r; }
        const a = val(lower(e.E1).lo); uint b = val(lower(e.E2).lo);
        if (isConst(b)) b = konst(ti.ty, constVal(b) & 0xFF);
        r.lo = binop(op == OProl ? Op.rol : Op.ror, ti.ty, a, b);
        return r;
    }
    case OPbtst:
    {
        const t1 = tinfo(e.E1);
        if (t1.kind != K.int_ || t1.ty < Ty.i32 || tinfo(e.E2).kind != K.int_) { bail("btst type"); return r; }
        const a = val(lower(e.E1).lo); uint b = val(lower(e.E2).lo);
        if (isConst(b)) b = konst(t1.ty, constVal(b) & (t1.ty == Ty.i64 ? 63 : 31));
        r.lo = binop(Op.and, t1.ty, binop(Op.shr, t1.ty, a, b), konst(t1.ty, 1));
        return r;
    }
    case OPcomma: lower(e.E1, true); return lower(e.E2, unused);
    case OPvoid: lower(e.E1); return r;
    case OPandand: case OPoror:
    {
        const t = newBlock(), f = newBlock(), j = newBlock();
        const hasValue = tinfo(e).kind == K.int_;
        // the second operand may be of type void: it is then evaluated for its effects
        elem* e2 = e.E2;
        if (tinfo(e2).kind == K.void_ || tinfo(e2).kind == K.agg)
        {
            const mid = newBlock();
            if (op == OPandand) lowerBranch(e.E1, mid, j); else lowerBranch(e.E1, j, mid);
            sealBlock(mid); startBlock(mid);
            lower(e2);
            jumpTo(j);
            sealBlock(t); sealBlock(f);
            sealBlock(j); startBlock(j);
            if (hasValue) bail("value of && with void operand");
            return r;
        }
        lowerBranch(e, t, f);
        sealBlock(t); startBlock(t); jumpTo(j);
        sealBlock(f); startBlock(f); jumpTo(j);
        sealBlock(j); startBlock(j);
        if (hasValue) r.lo = manualPhi(Ty.i32, j, konst(Ty.i32, 1), konst(Ty.i32, 0));
        return r;
    }
    case OPcond:
    {
        const t = newBlock(), f = newBlock(), j = newBlock();
        elem* colon = e.E2;
        if (colon.Eoper != OPcolon) { bail("cond without colon"); return r; }
        const ti = tinfo(e);
        lowerBranch(e.E1, t, f);
        sealBlock(t); startBlock(t);
        V a = lower(colon.E1);
        if (ti.kind == K.agg && !bailed) { a.lo = aggToMemory(a); a.addr = true; }
        jumpTo(j);
        sealBlock(f); startBlock(f);
        V b = lower(colon.E2);
        if (ti.kind == K.agg && !bailed) { b.lo = aggToMemory(b); b.addr = true; }
        jumpTo(j);
        sealBlock(j); startBlock(j);
        if (bailed) return r;
        final switch (ti.kind)
        {
            case K.void_: break;
            case K.int_: case K.flt: r.lo = manualPhi(ti.ty, j, val(a.lo), val(b.lo)); break;
            case K.pair: r.lo = manualPhi(Ty.i64, j, val(a.lo), val(b.lo)); r.hi = manualPhi(Ty.i64, j, val(a.hi), val(b.hi)); break;
            case K.agg: r.lo = manualPhi(Ty.i64, j, a.lo, b.lo); r.addr = true; break;
            case K.bad: bail("cond type"); break;
        }
        return r;
    }
    case OPcall: case OPucall: case OPcallns: case OPucallns:
        return lowerCall(e);
    case OPmemset: case OPmemcpy: case OPmemcmp:
        return lowerMemOp(e);
    case OPhalt:
        emitRaw(Op.trap, Ty.none, 0, 0, 0, Fpinned);
        return r;
    default:
        bail(oper_str(op));
        return r;
    }
}

// ---------------------------------------------------------------- functions

/// Build SSA for the function whose blocks start at startblock. Sets `bailed` if it cannot.
private void buildSsa(Symbol* sfunc, block* startblock)
{
    hasTry = false; frameAnchor = none;
    for (block* b = startblock; b; b = b.Bnext) if (b.bc == BC.try_) { hasTry = true; break; }
    const nv = classifySymbols(startblock);
    if (bailed) return;
    uint nblk = 0;
    for (block* b = startblock; b; b = b.Bnext)
    {
        nblk++;
        switch (b.bc)
        {
            case BC.goto_: case BC.iftrue: case BC.ret: case BC.retexp: case BC.exit: case BC.switch_: break;
            case BC.try_: case BC.jcatch: case BC.finally_: case BC.lpad: case BC.finRet:
                if (config.ehmethod != EHmethod.EH_DWARF) { bail("block kind"); return; }
                break;
            default: bail("block kind"); return;
        }
    }
    if (cast(ulong)(nblk * 4 + 64) * nv > (1 << 23)) { bail("too many variables"); return; }
    startSsa(nv);
    inblk.setLen(nblk); predsLeft.setLen(nblk); saveWeight.setLen(nblk);
    if (hasTry) { ehIn.setLen(nblk * 2); foreach (k; 0 .. nblk * 2) ehIn[k] = none; }
    {
        uint i = 0;
        for (block* b = startblock; b; b = b.Bnext, i++)
        {
            saveWeight[i] = b.Bweight; b.Bweight = i;
            predsLeft[i] = 0;
        }
        /* A block that only follows the one before it, which goes to it, continues that one's
         * SSA block (made as that one ends: `inblk` is none until then), as most of them do
         */
        mergeNext.setLen(nblk);
        foreach (k; 0 .. nblk) mergeNext[k] = 0;
        entryGoesOn = false;
        if (!hasTry && !kernNoMergeBlocks)
        {
            for (block* b = startblock; b; b = b.Bnext)
                foreach (sb; b.Bsucc[]) predsLeft[sb.Bweight]++;
            for (block* b = startblock; b; b = b.Bnext)
                if (b.bc == BC.goto_ && b.Bsucc.length == 1 && b.Bnext && b.Bsucc[0] is b.Bnext &&
                    b.Bnext.Bweight != 0 && predsLeft[b.Bnext.Bweight] == 1)
                    mergeNext[b.Bweight] = 1;
            entryGoesOn = predsLeft[0] == 0;    // the entry block goes on into the first
            foreach (k; 0 .. nblk) predsLeft[k] = 0;
        }
        i = 0;
        for (block* b = startblock; b; b = b.Bnext, i++)
            inblk[i] = (i ? mergeNext[i - 1] : entryGoesOn) ? none : newBlock();
    }
    scope (exit)
    {
        uint i = 0;
        for (block* b = startblock; b; b = b.Bnext, i++) b.Bweight = saveWeight[i];
    }
    block*[2] two;
    for (block* b = startblock; b; b = b.Bnext)
    {
        if (!hasTry) { foreach (sb; b.Bsucc[]) predsLeft[sb.Bweight]++; continue; }
        if (b.bc == BC.switch_) foreach (sb; b.Bsucc[]) predsLeft[sb.Bweight]++;
        else foreach (k; 0 .. realSuccs(b, two)) predsLeft[two[k].Bweight]++;
        // any block of a try may end up with calls that unwind to its handlers
        for (block* t = b.Btry; t; t = t.Btry)
        {
            bool isCatch;
            block* h = handlerEntry(t, isCatch);
            if (!h) { bail("try shape"); return; }
            predsLeft[h.Bweight]++;
        }
    }

    lowerParams(sfunc);
    if (bailed) return;
    void lowered(uint to) { if (--predsLeft[to] == 0) sealBlock(inblk[to]); }
    if (entryGoesOn) inblk[0] = cur;
    else
    {
        jumpTo(inblk[0]);
        predsLeft[0]++;         // the edge from the entry block
        lowered(0);
    }
    lowerBlocks(sfunc, startblock);
}

/// The SSA state, for nv variables
private void startSsa(uint nv)
{
    ssaReset(nv);
    maxOutArgs = 0; hasCalls = false;
    scN = 0; scLate.n = 0;
    kernSinCos = a64 && (config.exe == EX_OSX64 || kernSinCosTest) && go.mfoptim != 0;
    retReg1 = retReg2 = noReg;
    paramTmp.n = 0; argTmp.n = 0; pendTmp.n = 0;
}

/// The entry block: makes it, reads the parameters into their variables or frame objects
private void lowerParams(Symbol* sfunc)
{
    entry = newBlock();
    sealBlock(entry); startBlock(entry);
    foreach (i; 0 .. nsym)
    {
        Symbol* s = globsym[i];
        auto fo = &frameObjs[i];
        if (s.Sclass == SC.fastpar)
        {
            const r1 = s.Spreg, r2 = s.Spreg2;
            if (fo.state == 1) writeVar(fo.var, entry, emitRaw(Op.param, fo.ty, 0, 0, r1, Fpinned));
            else if (fo.state == 3)
            {   // floats in consecutive registers
                foreach (k; 0 .. fo.nf) writeVar(fo.var + k, entry, emitRaw(Op.param, Ty.f32, 0, 0, r1 + k, Fpinned));
            }
            else if (fo.state == 2)
            {
                if (r2 == NOREG) { bail("pair parameter in one register"); return; }
                writeVar(fo.var, entry, emitRaw(Op.param, Ty.i64, 0, 0, r1, Fpinned));
                writeVar(fo.var + 1, entry, emitRaw(Op.param, Ty.i64, 0, 0, r2, Fpinned));
            }
        }
    }
    // the registers of parameters living in memory are stored after all are read
    foreach (i; 0 .. nsym)
    {
        Symbol* s = globsym[i];
        auto fo = &frameObjs[i];
        if (s.Sclass == SC.fastpar && fo.state == 0)
        {
            const r1 = s.Spreg, r2 = s.Spreg2;
            const sz = fo.size;
            ubyte pty(reg_t r, uint n) { return r >= fpBase ? (n <= 4 ? Ty.f32 : Ty.f64) : Ty.i64; }
            const fa = frameAddr(i, 0);
            if (a64 && !a64RegsOk(s.ty(), s.Stype))
            {
                uint hn, he;
                if (a64HfaMem(s.ty(), s.Stype, hn, he))
                {   // consecutive floating point registers
                    foreach (k; 0 .. hn)
                    {
                        pendTmp.push(emitRaw(Op.param, he == 4 ? Ty.f32 : Ty.f64, 0, 0, r1 + k, Fpinned));
                        pendTmp.push(fa); pendTmp.push(k * he);
                    }
                }
                else
                {   // the register has the address of the caller's copy
                    byRefTmp.push(emitRaw(Op.param, Ty.i64, 0, 0, r1, Fpinned)); byRefTmp.push(fa); byRefTmp.push(sz);
                }
                continue;
            }
            if (r2 != NOREG && sz <= 8) { bail("two registers for a small parameter"); return; }
            const t1 = pty(r1, sz < 8 ? sz : 8);
            pendTmp.push(emitRaw(Op.param, t1, 0, 0, r1, Fpinned)); pendTmp.push(fa); pendTmp.push(0);
            if (r2 != NOREG)
            {
                const t2 = pty(r2, sz - 8);
                pendTmp.push(emitRaw(Op.param, t2, 0, 0, r2, Fpinned)); pendTmp.push(fa); pendTmp.push(8);
            }
        }
    }
    for (uint k = 0; k < pendTmp.n; k += 3)
        store(ins[pendTmp[k]].ty, Addr(pendTmp[k + 1], pendTmp[k + 2]), pendTmp[k]);
    pendTmp.n = 0;
    for (uint k = 0; k < byRefTmp.n; k += 3)
        aggCopy(byRefTmp[k + 1], byRefTmp[k], byRefTmp[k + 2]);
    byRefTmp.n = 0;
    {
        // parameters passed on the stack
        uint off = 0;
        foreach (i; 0 .. nsym)
        {
            Symbol* s = globsym[i];
            auto fo = &frameObjs[i];
            if (s.Sclass != SC.parameter) continue;
            if (s.Sflags & SFLdouble) { bail("float passed as double"); return; }
            if (a64)
            {   // as stackoffsets() of the code generator has it
                import dmd.backend.arm.cod1 : aarch64StackAggregate;
                uint al = fo.alignment > 16 ? 16 : fo.alignment;
                uint slot = 0;
                if (type_zeroSize(s.Stype, tybasic(sfunc.Stype.Tty)))
                {
                    off = (off + 7) & ~7;
                    fo.offset = off;
                    continue;
                }
                if (config.exe == EX_OSX64)
                {
                    if (tyaggregate(s.ty())) aarch64StackAggregate(s.Stype, slot, al);
                    off = (off + al - 1) & ~(al - 1);
                }
                else if (al >= 16) off = (off + 15) & ~15;
                else off = (off + 7) & ~7;
                fo.offset = off;
                off += slot ? slot : fo.size ? fo.size : 1;
            }
            else
            {
                const al = fo.alignment >= 16 ? 16 : 8;
                off = (off + al - 1) & ~(al - 1);
                fo.offset = off;
                off += fo.size;
            }
            if (fo.state == 1) writeVar(fo.var, entry, load(fo.ty, Addr(frameAddr(i, 0), 0)));
            else if (fo.state == 2)
            {
                writeVar(fo.var, entry, load(Ty.i64, Addr(frameAddr(i, 0), 0)));
                writeVar(fo.var + 1, entry, load(Ty.i64, Addr(frameAddr(i, 0), 8)));
            }
        }
    }
}

/// End the current block returning v, a value of type ety/et (ti); retFields: the value is
/// the rsz bytes from roff of the aggregate rsi held as fields
void retValue(Symbol* sfunc, V v, TI ti, tym_t ety, type* et, bool retFields, uint rsi, uint roff, uint rsz)
{
    const tyf = sfunc.ty();
    reg_t r1 = NOREG, r2 = NOREG;
    if (ti.kind == K.bad) { bail("return type"); return; }
    if (ti.kind == K.void_) { }
    else if (!a64) allocretregs(cgstate, ety, et, tyf, r1, r2);
    else
    {   // the function's return type says how the value is returned, which the type of e may no longer
        type* tret = sfunc.Stype.Tnext;
        type* tr = tret && tyaggregate(tret.Tty) ? tret : et;
        if (!a64RetRegs(ety, tr, tyf, r1, r2))
        {
            uint hn, he;
            if (!a64HfaMem(tr.Tty, tr, hn, he)) { bail("aggregate result"); return; }
            if (ti.kind == K.void_ || (!v.addr && v.lo == none)) { bail("aggregate result value"); return; }
            // the code returning loads the floating point registers
            uint src;
            if (retFields) src = fieldsToMemory(rsi, roff, rsz).lo;
            else if (ti.kind == K.agg) src = aggToMemory(v);
            else
            {   // the aggregate as a value of another type
                src = frameAddr(newTemp(16), 0);
                store(ti.ty, Addr(src, 0), val(v.lo));
                if (ti.kind == K.pair) store(Ty.i64, Addr(src, 8), val(v.hi));
            }
            endBlock();
            B[cur].term = Term.retv; B[cur].cond = src; B[cur].retHi = none;
            B[cur].retHfaN = cast(ubyte)hn; B[cur].retHfaEsz = cast(ubyte)he;
            return;
        }
        if ((ti.kind == K.int_ || ti.kind == K.flt) && r2 != NOREG) { bail("return class"); return; }
    }
    if ((r1 != NOREG && r1 >= regLim) || (r2 != NOREG && r2 >= regLim)) { bail("return register"); return; }
    V p;
    final switch (ti.kind)
    {
        case K.void_: break;
        case K.int_: p.lo = widen(val(v.lo), ety, ti.ty); break;
        case K.flt: p.lo = val(v.lo); break;
        case K.pair: p.lo = val(v.lo); p.hi = val(v.hi); if (r2 == NOREG) bail("pair returned in one register"); break;
        case K.agg:
            if (r1 == NOREG) { if (ti.size) bail("aggregate returned in memory"); break; }
            p = aggToRegs(v, ti.size, r1, r2);
            if (r2 == NOREG) p.hi = none;
            break;
        case K.bad: assert(0);
    }
    if (bailed) return;
    endBlock();
    if (p.lo == none || r1 == NOREG) B[cur].term = Term.ret;
    else
    {
        const q1 = cast(ubyte)r1, q2 = r2 == NOREG ? noReg : cast(ubyte)r2;
        if (retReg1 != noReg && (retReg1 != q1 || retReg2 != q2)) { bail("return registers differ"); return; }
        retReg1 = q1; retReg2 = q2;
        B[cur].term = Term.retv; B[cur].cond = p.lo; B[cur].retHi = p.hi;
    }
}

/// The input blocks, after the entry block
private void lowerBlocks(Symbol* sfunc, block* startblock)
{
    void lowered(uint to) { if (--predsLeft[to] == 0) sealBlock(inblk[to]); }
    block*[2] two;
    uint bi = 0;
    for (block* b = startblock; b; b = b.Bnext, bi++)
    {
        if (!(bi ? mergeNext[bi - 1] : entryGoesOn)) startBlock(inblk[bi]);
        if (dbgLines) setLine(b.Bsrcpos);
        const nsucc = cast(uint)b.Bsucc.length;
        const s0 = nsucc > 0 ? inblk[b.Bsucc[0].Bweight] : none;
        const s1 = nsucc > 1 ? inblk[b.Bsucc[1].Bweight] : none;
        elem* e = b.Belem;
        ehHandlers.n = 0; ehCatch.n = 0; ehA = ehD = none;
        if (hasTry) { ehA = ehIn[bi * 2]; ehD = ehIn[bi * 2 + 1]; }
        for (block* t = b.Btry; t; t = t.Btry)
        {
            bool isCatch;
            block* h = handlerEntry(t, isCatch);
            ehHandlers.push(inblk[h.Bweight]);
            ehCatch.push(isCatch ? cast(long)cast(size_t)cast(void*)h : 0);
        }
        switch (b.bc)
        {
            case BC.jcatch: case BC.lpad:
                // AArch64: the landing pad moves x0 and x1 on to the scratch registers x14 and x15
                ehA = emitRaw(Op.ehreg, Ty.i64, 0, 0, a64 ? 14 : AX, Fpinned);
                ehD = emitRaw(Op.ehreg, Ty.i32, 0, 0, a64 ? 15 : DX, Fpinned);
                goto case BC.try_;
            case BC.try_:
                if (e) lower(e, true);
                if (nsucc < 1) { bail("goto successors"); return; }
                if (ehA != none && !e)
                {   // the registers are read by the block behind an empty landing pad
                    block* sb = b.Bsucc[0];
                    uint np = 0;
                    for (block* q = startblock; q; q = q.Bnext)
                        foreach (k; 0 .. realSuccs(q, two)) if (two[k] is sb) np++;
                    if (np == 1 && sb.bc != BC.jcatch && sb.bc != BC.lpad) { ehIn[sb.Bweight * 2] = ehA; ehIn[sb.Bweight * 2 + 1] = ehD; }
                }
                jumpTo(s0);
                break;
            case BC.finally_:
                if (e) lower(e, true);
                if (nsucc < 2) { bail("goto successors"); return; }
                jumpTo(s1);
                break;
            case BC.finRet:
                if (e) lower(e, true);
                if (b.Bnext) jumpTo(inblk[b.Bnext.Bweight]);
                else { endBlock(); B[cur].term = Term.exit; }
                break;
            case BC.goto_:
                if (e) lower(e, true);
                if (nsucc != 1 && !(hasTry && nsucc == 2)) { bail("goto successors"); return; }
                if (mergeNext[bi])
                {
                    if (bailed) return;
                    inblk[bi + 1] = cur;    // the next block goes on here
                    continue;
                }
                jumpTo(s0);
                break;
            case BC.iftrue:
                if (nsucc != 2 || !e) { bail("iftrue successors"); return; }
                lowerBranch(e, s0, s1);
                break;
            case BC.ret:
                if (e) lower(e, true);
                endBlock(); B[cur].term = Term.ret;
                break;
            case BC.retexp:
            {
                if (!e) { bail("retexp without value"); return; }
                const ti = tinfo(e);
                // floats held as variables that are returned in registers: no reading them as words
                uint rsi, roff, rsz;
                bool retFields = false;
                if (a64)
                {
                    type* tret0 = sfunc.Stype.Tnext;
                    uint hn0, he0;
                    elem* el = e;
                    while (el.Eoper == OPcomma) el = el.E2;
                    if (tret0 && tyaggregate(tret0.Tty) && a64HfaMem(tret0.Tty, tret0, hn0, he0) && he0 == 4 &&
                        wholeOfFields(el, tinfo(el), rsi, roff, rsz) && rsz == hn0 * 4 && tinfo(el).size == ti.size)
                        retFields = true;
                }
                V v;
                if (retFields)
                {
                    for (elem* t = e; t.Eoper == OPcomma; t = t.E2) { lower(t.E1, true); if (bailed) return; }
                    v.lo = konst(Ty.i64, 0);
                }
                else v = lower(e);
                if (bailed) return;
                retValue(sfunc, v, ti, e.Ety, e.ET, retFields, rsi, roff, rsz);
                break;
            }
            case BC.exit:
                if (e) lower(e, true);
                endBlock(); B[cur].term = Term.exit;
                break;
            case BC.switch_:
            {
                if (!e || nsucc != b.Bswitch.length + 1) { bail("switch shape"); return; }
                const ti = tinfo(e);
                if (ti.kind != K.int_) { bail("switch type"); return; }
                uint v = val(lower(e).lo);
                if (bailed) return;
                const bits = ti.size * 8;
                if (bits < 64) v = ext(Op.zext, Ty.i64, v, bits);
                endBlock();
                B[cur].term = Term.sw; B[cur].cond = v; B[cur].s0 = swsucc.n; B[cur].s1 = nsucc;
                foreach (k; 0 .. nsucc)
                {
                    const t = inblk[b.Bsucc[k].Bweight];
                    swsucc.push(t); addEdge(cur, t);
                    long cv = k ? b.Bswitch[k - 1] : 0;
                    if (bits < 64) cv &= (1L << bits) - 1;
                    swval.push(cv);
                }
                break;
            }
            default:
                bail("block kind");
                return;
        }
        if (bailed) return;
        if (!hasTry || b.bc == BC.switch_) foreach (sb; b.Bsucc[]) lowered(cast(uint)sb.Bweight);
        else
        {
            foreach (k; 0 .. realSuccs(b, two)) lowered(cast(uint)two[k].Bweight);
            for (block* t = b.Btry; t; t = t.Btry)
            {
                bool isCatch;
                lowered(cast(uint)handlerEntry(t, isCatch).Bweight);
            }
        }
    }
    foreach (i; 0 .. B.n) if (!B[i].sealed) sealBlock(i);   // unreachable cycles
    phiNext.setLen(ins.n);
}

// ---------------------------------------------------------------- driver

private __gshared
{
    int kernOn = -1;
    bool kernWhy, kernAll;
    const(char)* kernName;
    bool kernLog, kernDump, kernNoWordCopy;
    const(char)* kernDumpName;
    long kernMax = long.max, kernCount;
    ulong statDone, statBailed, statDirect, statDirectBailed;
    bool kernPassTime;              // DMD_KERN_PASSTIME=1: time spent in each pass, printed at exit
    ulong[24] passTicks; uint[24] passCalls; ulong passLast, passIns, passLive, passPlaced, passBlocks, passReach, passEmpty, passMerge, passMerge0, passBlocks0;
    struct Why { const(char)* why; uint n; }
    Why[64] whys;
}

private extern (C) void kernStats()
{
    fprintf(stderr, "KERN compiled %llu, left to the old code generator %llu\n", statDone, statBailed);
    fprintf(stderr, "KERN lowered directly %llu, direct lowering left to the elem path %llu\n", statDirect, statDirectBailed);
    {
        import dmd.backend.kern.inl : statInlined, statKept, statRejected, statUsed, statAheadKept, statAheadUsed;
        fprintf(stderr, "KERN bodies kept for inlining %llu (expanded %llu), calls expanded %llu, not fitting %llu\n", statKept, statUsed, statInlined, statRejected);
        fprintf(stderr, "KERN compiled ahead: kept %llu, expanded %llu\n", statAheadKept, statAheadUsed);
    }
    foreach (ref w; whys)
        if (w.why) fprintf(stderr, "  %6u %s\n", w.n, w.why);
    if (kernPassTime)
    {
        import core.time : MonoTime, ticksToNSecs;
        static immutable string[24] names = ["build", "inline", "cfg", "promote", "unroll", "rotate", "strength+gvn",
            "fold", "ifconvert", "dce+sink", "savebody", "vectorise", "generate", "", "", "", "", "", "", "", "", "", "", ""];
        ulong total = 0;
        foreach (t; passTicks) total += t;
        foreach (k, t; passTicks)
            if (passCalls[k]) fprintf(stderr, "  pass %-14.*s %7.1f ms %5.1f%%  %u\n", cast(int)names[k].length, names[k].ptr,
                ticksToNSecs(cast(long)t) / 1e6, total ? 100.0 * t / total : 0.0, passCalls[k]);
        {
            import dmd.backend.kern.ssa : subTicks, subCalls;
            static immutable string[8] sub = ["analyzeCfg", "cleanPhis", "resolveAll", "dce", "layout", "liveness", "regalloc", "emit"];
            foreach (k, t; subTicks)
                fprintf(stderr, "    (%-12.*s %7.1f ms %5.1f%%  %u)\n", cast(int)sub[k].length, sub[k].ptr,
                    ticksToNSecs(cast(long)t) / 1e6, total ? 100.0 * t / total : 0.0, subCalls[k]);
        }
        fprintf(stderr, "  after build: blocks %llu, jmp to single-pred %llu\n", passBlocks0, passMerge0);
        fprintf(stderr, "  pass %-14s %7.1f ms; instructions %llu, blocks %llu (reached %llu, empty %llu, jmp to single-pred %llu) live %llu in-reached-ranges %llu\n", "total".ptr, ticksToNSecs(cast(long)total) / 1e6, passIns, passBlocks, passReach, passEmpty, passMerge, passLive, passPlaced);
    }
}

/// Charges the time since the last call to pass `k`
private void passTime(uint k)
{
    if (!kernPassTime) return;
    import core.time : MonoTime;
    const now = MonoTime.currTime.ticks;
    passTicks[k] += now - passLast; passCalls[k]++;
    passLast = now;
}

/// Is the kernel switched on? (DMD_KERN=1; DMD_KERN=all also without -O)
/// Whether writefunc() skips, for a function the kernel compiles, what only the old optimizer
/// and code generator need (DMD_KERN_NOLEAN=1 keeps it, to compare)
bool kernLean()
{
    __gshared int on = -1;
    if (on < 0) on = getenv("DMD_KERN_NOLEAN") is null;
    return on != 0;
}

/// Test switch: no doptelem() before the kernel (DMD_KERN_NODOPT=1)
bool kernNoDopt()
{
    __gshared int on = -1;
    if (on < 0) on = getenv("DMD_KERN_NODOPT") !is null;
    return on != 0;
}

bool kernEnabled(bool optimizing)
{
    if (kernOn < 0)
    {
        const p = getenv("DMD_KERN");
        kernOn = p !is null && p[0] != '0';
        if (kernOn)
        {
            kernAll = strcmp(p, "all") == 0;
            kernWhy = getenv("DMD_KERN_WHY") !is null;
            kernName = getenv("DMD_KERN_NAME");
            kernLog = getenv("DMD_KERN_LOG") !is null;
            kernThenFirst = getenv("DMD_KERN_THENFIRST") !is null;
            kernNoRetOrder = getenv("DMD_KERN_NORETORDER") !is null;
            kernNoSroa = getenv("DMD_KERN_NOSROA") !is null;
            kernNoPromote = getenv("DMD_KERN_NOPROMOTE") !is null;
            kernNoFold = getenv("DMD_KERN_NOFOLD") !is null;
            { import dmd.backend.kern.ssa : kernNoThread; kernNoThread = getenv("DMD_KERN_NOTHREAD") !is null; }
            kernNoSel = getenv("DMD_KERN_NOSEL") !is null;
            kernNoLoops = getenv("DMD_KERN_NOLOOPS") !is null;
            kernNoUnroll = getenv("DMD_KERN_NOUNROLL") !is null;
            kernNoFields = getenv("DMD_KERN_NOFIELDS") !is null;
            kernNoHfaFields = getenv("DMD_KERN_NOHFAFIELDS") !is null;
            if (auto m = getenv("DMD_KERN_HFAMAX")) kernHfaMax = atoi(m);
            kernHfaLog = getenv("DMD_KERN_HFALOG") !is null;
            kernSinCosTest = getenv("DMD_KERN_SINCOS") !is null;     // (for tests on other systems, with a __sincos_stret of their own)
            kernNoRotate = getenv("DMD_KERN_NOROTATE") !is null;
            kernNoStoreFwd = getenv("DMD_KERN_NOSTOREFWD") !is null;
            kernNoIv = getenv("DMD_KERN_NOIV") !is null;
            kernNoLoadHoist = getenv("DMD_KERN_NOLOADHOIST") !is null;
            {
                import dmd.backend.kern.alloc : noFloatWant;
                import dmd.backend.kern.alloc : noPathLive;
                noFloatWant = getenv("DMD_KERN_NOFLOATWANT") !is null;
                noPathLive = getenv("DMD_KERN_NOPATHLIVE") !is null;
            }
            {
                import dmd.backend.kern.unroll : unrollLog;
                unrollLog = getenv("DMD_KERN_UNROLLLOG") !is null;
            }
            kernNoSmallCopy = getenv("DMD_KERN_NOSMALLCOPY") !is null;
            {
                import dmd.backend.kern.inl : kernNoInline, inlLog;
                kernNoInline = getenv("DMD_KERN_NOINLINE") !is null;
                inlLog = getenv("DMD_KERN_INLLOG") !is null;
            }
            kernNoMagic = getenv("DMD_KERN_NOMAGIC") !is null;
            kernDumpName = getenv("DMD_KERN_DUMP");     // 1: every function; else those with this in their name
            kernNoWordCopy = getenv("DMD_KERN_NOWORDCOPY") !is null;
            if (const m = getenv("DMD_KERN_MAX")) { import core.stdc.stdlib : atol; kernMax = atol(m); }
            kernPassTime = getenv("DMD_KERN_PASSTIME") !is null;
            kernNoMergeBlocks = getenv("DMD_KERN_NOMERGEBLOCKS") !is null;
            { import dmd.backend.kern.ssa : subTimeOn; subTimeOn = kernPassTime; }
            if (kernWhy || kernPassTime) atexit(&kernStats);
        }
    }
    return kernOn && (optimizing || kernAll);
}

/**
 * Compile sfunc with the kernel into its code buffer.
 * Returns: true if it did, and kernWrite() is to follow in place of codgen();
 *      false if the function is left to the optimizer and tree code generator
 */
bool kernBuild(Symbol* sfunc, block* startblock)
{
    import dmd.backend.kern.x64 : x64Generate;
    import dmd.backend.kern.a64 : a64Generate;

    if (kernPrebuilt)
    {   // compiled by kernDirectEnd()
        if (sfunc !is prebuiltSym)
        {
            fprintf(stderr, "KERN prebuilt %s, writing %s\n", prebuiltSym.Sident.ptr, sfunc.Sident.ptr);
            import core.stdc.stdlib : abort;
            abort();
        }
        kernPrebuilt = false;
        return true;
    }
    {
        kernSetup(sfunc);
        if (!bailed && kernDump)
        {
            import dmd.backend.debugprint : WRfunc;
            WRfunc("kern", sfunc, startblock);
        }
        if (kernPassTime) { import core.time : MonoTime; passLast = MonoTime.currTime.ticks; }
        if (!bailed) buildSsa(sfunc, startblock);
    }
    passTime(0);
    return kernFinish(sfunc);
}

/* ---------------------------------------------------------------- building from the typed tree

   The glue's direct lowering (dmd.glue.kdirect) builds the SSA of a function itself:
   kernDirectBegin(), then kernAccess() and the like for each access of a local, then
   kernDirectStart(), the blocks and instructions, kernDirectEnd(); writefunc() then calls
   kernBuild(), which goes on from there.
 */

private __gshared Symbol* prebuiltSym;
__gshared bool kernPrebuilt;    // the SSA of the function about to be written is built

/// Begin the SSA of sfunc, whose symbols are those of its Flocsym. Returns: false if the kernel cannot have it.
bool kernDirectBegin(Symbol* sfunc)
{
    kernPrebuilt = false;
    const n = sfunc.Sfunc.Flocsym.length;
    globsym.setLength(n);
    foreach (si; 0 .. n)
    {
        Symbol* s = sfunc.Sfunc.Flocsym[si];
        globsym[si] = s;
        s.Ssymnum = si;
    }
    kernSetup(sfunc);
    if (kernPassTime) { import core.time : MonoTime; passLast = MonoTime.currTime.ticks; }
    if (bailed) return false;
    hasTry = false; frameAnchor = none;
    classifyInit();
    return !bailed;
}

/// An access of `size` bytes (as type ety/et) at offset off of local s
void kernAccess(Symbol* s, ulong off, tym_t ety, type* et, bool write)
{
    access(s, off, tinfo(ety, et), write);
}

/// The address of local s is taken (it lives in memory)
void kernAddressTaken(Symbol* s)
{
    const si = localIndex(s);
    if (si != none) frameObjs[si].state = 0;
}

/// Local aggregates a and b are copied to each other whole
void kernCopied(Symbol* a, Symbol* b)
{
    const x = localIndex(a), y = localIndex(b);
    if (x == none || y == none || !frameObjs[x].agg || !frameObjs[y].agg || frameObjs[x].size != frameObjs[y].size) return;
    const ca = classOf(x), cb = classOf(y);
    if (ca != cb) copyClass[ca] = cb;
}

/// After the accesses: the SSA state and the entry block, which is current. Returns: false if bailed.
bool kernDirectStart(Symbol* sfunc)
{
    const nv = classifyFinish();
    if (bailed) return false;
    if (cast(ulong)(4 * 64 + 64) * nv > (1 << 23)) { bail("too many variables"); return false; }
    startSsa(nv);
    ehHandlers.n = 0; ehCatch.n = 0; ehA = ehD = none;     // no try blocks: calls do not unwind into one
    lowerParams(sfunc);
    return !bailed;
}

/* The end of the function's blocks: it is optimized and its code generated, which
 * writefunc(), to follow, writes. Returns: false if the kernel cannot have it.
 */
bool kernDirectEnd(Symbol* sfunc)
{
    if (bailed) return false;
    foreach (i; 0 .. B.n) if (!B[i].sealed) sealBlock(i);   // unreachable cycles
    phiNext.setLen(ins.n);
    passTime(0);
    assert(!funcsym_p);
    funcsym_p = sfunc;          // (for what the passes print)
    const ok = kernFinish(sfunc);
    funcsym_p = null;
    if (!ok) return false;
    kernPrebuilt = true;
    prebuiltSym = sfunc;
    statDirect++;
    return true;
}

/// Bail out of a direct build: kernBuild() counts it if writefunc() follows, else this does
void kernDirectFailed()
{
    kernPrebuilt = false;
    statDirectBailed++;
    if (kernWhy && bailWhy)
    {
        foreach (ref w; whys)
        {
            if (!w.why) w.why = bailWhy;
            if (w.why == bailWhy || strcmp(w.why, bailWhy) == 0) { w.n++; break; }
        }
    }
}

/// Set up for compiling sfunc, and check what the kernel cannot have
private void kernSetup(Symbol* sfunc)
{
    bailed = false; bailWhy = null;
    if (kernDumpName)
    {
        import core.stdc.string : strstr;
        kernDump = strcmp(kernDumpName, "1") == 0 || strstr(sfunc.Sident.ptr, kernDumpName) !is null;
    }
    hfaRetVal.n = 0;
    func_t* f = sfunc.Sfunc;
    const tyf = tybasic(sfunc.ty());
    a64 = config.target_cpu == TARGET_AArch64;
    fpBase = a64 ? 32 : 16;
    regLim = a64 ? 64 : 32;
    __gshared int noFloor = -1;
    if (noFloor < 0) noFloor = getenv("DMD_KERN_NOFLOOR") !is null;
    haveSel = true; haveSelF = a64; haveFloorConv = !noFloor;
    cgstate.AArch64 = a64;      // the functions shared with the code generator that deal with calling conventions look at it
    if (a64 ? config.objfmt != OBJ_ELF && config.objfmt != OBJ_MACH : !I64 || config.objfmt != OBJ_ELF) bail("target");
    else if (sfunc.ty() & mTYnaked) bail("naked");
    else if (tyf == TYifunc) bail("interrupt function");
    else if (variadic(sfunc.Stype)) bail("variadic function");
    else if (f.Fflags & Fjmonitor) bail("synchronized");
    else if (f.Fflags & Ffakeeh) bail("fake eh");
    else if (config.flags & (CFGtrace | CFGstack)) bail("profiling or stack checking");
    else if (eecontext.EEcompile || eecontext.EEelem) bail("debugger expression");
    else if (kernName && strncmp(sfunc.Sident.ptr, kernName, strlen(kernName)) != 0) bail("not selected");
    else if (kernCount >= kernMax) bail("not selected");
    dbgLines = config.fulltypes != 0;
}

/// Optimize and generate the SSA that is built
private bool kernFinish(Symbol* sfunc)
{
    import dmd.backend.kern.x64 : x64Generate;
    import dmd.backend.kern.a64 : a64Generate;

    if (kernPassTime && !bailed)
    {
        foreach (bi; 0 .. B.n)
        {
            auto b = &B[bi];
            if (b.term == Term.jmp && B[b.s0].npred == 1 && b.s0 != entry) passMerge0++;
        }
        passBlocks0 += B.n;
    }
    curLine = 0;
    if (!bailed && kernDump) ssaDump("built");
    if (!bailed)
    {
        import dmd.backend.kern.inl : inlineCalls;
        inlineCalls();
        if (kernDump) ssaDump("inlined");
        mergeReturns();
        passTime(1);
        analyzeCfg();
        passTime(2);
        if (irreducible()) bail("irreducible control flow");
        else if (!kernNoPromote && promoteFrameObjects())
        {
            resolveAll();
            if (kernDump) ssaDump("promoted");
        }
        else if (kernNoLoops)
        {
            foreach (bi; 0 .. B.n)
                if (B[bi].reach && B[bi].loop != none) { bail("loop"); break; }
        }
    }
    if (!bailed)
    {
        exposed.n = 0;
        cleanPhis();
        passTime(3);
        if (!kernNoUnroll)
        {
            import dmd.backend.kern.unroll : unrollLoops;
            uint rounds = 0;
            while (rounds++ < 16 && unrollLoops()) { analyzeCfg(); cleanPhis(); }
            if (kernDump && rounds > 1) ssaDump("unrolled");
            if (!kernNoFold)
            {
                import dmd.backend.kern.unroll : foldPhiWebs, mergeHeads, peelLoops;
                void again() { analyzeCfg(); cleanPhis(); resolveAll(); }
                rounds = 0;
                while (rounds < 8 && peelLoops())
                {
                    rounds++;
                    again();
                    if (foldBranches()) again();
                    if (foldPhiWebs()) { resolveAll(); if (foldBranches()) again(); }
                    if (mergeHeads()) again();
                }
                if (kernDump && rounds) ssaDump("peeled");
            }
            passTime(4);
        }
        if (!kernNoRotate)
        {
            import dmd.backend.kern.unroll : rotateLoops;
            uint rounds = 0;
            while (rounds < 24 && rotateLoops(rounds == 0)) { rounds++; analyzeCfg(); cleanPhis(); }
            rounds++;
            if (kernDump && rounds > 1) ssaDump("rotated");
            passTime(5);
        }
        __gshared int noMem = -1;
        if (noMem < 0) noMem = getenv("DMD_KERN_NOMEM") !is null;
        if (!noMem) { import dmd.backend.kern.mem : carryLoads, keepFromBefore; if (carryLoads()) cleanPhis(); if (keepFromBefore()) cleanPhis(); }
        reduceStrength();
        gvnLicm();
        foreach (ri; 0 .. rpoList.n) resolveHoisted(B[rpoList[ri]]);     // operands that became copies
        passTime(6);
        if (!kernNoFold)
        {
            useKnownConds();
            bool changed = foldBranches();
            if (changed)
            {   // (a block jumped over may be left with one value for what it tests)
                const again = threadedLast;
                analyzeCfg(); cleanPhis(); resolveAll();
                if (again && foldBranches()) { analyzeCfg(); cleanPhis(); resolveAll(); }
            }
            passTime(7);
            if (!kernNoSel && ifConvert()) { ifConvertedCfg(); resolveAll(); }
            passTime(8);
        }
        if (scLate.n > 1) pairSinCosLate();
        if (!noMem) { import dmd.backend.kern.mem : deadStores; deadStores(); }
        dce();
        if (!kernNoFold) sinkBranchConds();
        passTime(9);
        if (kernDump) ssaDump("optimized");
        {
            import dmd.backend.kern.inl : saveBody;
            saveBody(sfunc);
        }
        passTime(10);
        {
            import dmd.backend.kern.vec : vectorizeLoops;
            if (vectorizeLoops())
            {
                analyzeCfg();
                foreach (v; 0 .. ins.n) ins[v].fl &= cast(ushort) ~cast(int) Flive;
                dce();
                if (kernDump) ssaDump("vectorised");
                if (getenv("DMD_KERN_VECLOG")) fprintf(stderr, "KERN vectorised %s\n", sfunc.Sident.ptr);
            }
        }
        if (a64) forwardHfaReturns();
        {
            import dmd.backend.kern.slp : slpStores;
            import dmd.backend.kern.vec : vectorised;
            if (slpStores())
            {
                vectorised = true;
                foreach (v; 0 .. ins.n) ins[v].fl &= cast(ushort) ~cast(int) Flive;
                dce();
                if (kernDump) ssaDump("vectors in straight line code");
            }
        }
        if (useIndexRanges())
        {
            foreach (v; 0 .. ins.n) ins[v].fl &= cast(ushort) ~cast(int) Flive;
            dce();
            if (kernDump) ssaDump("indices");
        }
        passTime(11);
        if (kernPassTime)
        {
            passIns += ins.n; passBlocks += B.n; passReach += rpoList.n;
            foreach (v; 0 .. ins.n) if (ins[v].fl & Flive) passLive++;
            foreach (ri; 0 .. rpoList.n) passPlaced += B[rpoList[ri]].last - B[rpoList[ri]].first;
            foreach (ri; 0 .. rpoList.n)
            {
                auto b = &B[rpoList[ri]];
                uint nreal = 0;
                foreach (v; b.first .. b.last) if ((ins[v].fl & Flive) && blockOf[v] == rpoList[ri]) nreal++;
                if (nreal == 0 && b.phiHead == none) passEmpty++;
                if (b.term == Term.jmp && B[b.s0].npred == 1 && b.s0 != entry) passMerge++;
            }
        }
        if (a64) a64Generate(sfunc); else x64Generate(sfunc);
        passTime(12);
    }
    if (bailed)
    {
        statBailed++;
        if (kernWhy)
        {
            foreach (ref w; whys)
            {
                if (!w.why) w.why = bailWhy;
                if (w.why == bailWhy || strcmp(w.why, bailWhy) == 0) { w.n++; break; }
            }
            if (getenv("DMD_KERN_WHY")[0] == '2')
                fprintf(stderr, "KERN %s: %s\n", sfunc.Sident.ptr, bailWhy);
        }
        return false;
    }
    statDone++;
    kernCount++;
    if (kernLog) fprintf(stderr, "KERN %d %s\n", cast(int)kernCount, sfunc.Sident.ptr);
    return true;
}


/* A floating point aggregate returned in registers that is only written by stores in the returning
 * block: those values go to the registers, the stores are dropped (hfaRetVal)
 */
private void forwardHfaReturns()
{
    hfaRetVal.setLen(B.n * 4);
    foreach (k; 0 .. B.n * 4) hfaRetVal[k] = none;
    __gshared int noHfaRet = -1;
    if (noHfaRet < 0) noHfaRet = getenv("DMD_KERN_NOHFARET") !is null;
    if (noHfaRet) return;
    bool any;
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        auto blk = &B[b];
        if (blk.term != Term.retv || !blk.retHfaN) continue;
        const fa = resolve(blk.cond);
        if (ins[fa].op != Op.frameaddr || ins[fa].c == outObj || ins[fa].c >= frameObjs.n || ins[fa].a != 0) continue;
        const obj = ins[fa].c;
        if (frameObjs[obj].pinned || frameObjs[obj].stackParam) continue;
        const n = blk.retHfaN, esz = blk.retHfaEsz;
        const fty = esz == 4 ? Ty.f32 : Ty.f64;
        bool ok = true;
        bool isObj(uint x) { x = resolve(x); return x != none && ins[x].op == Op.frameaddr && ins[x].c == obj; }
        // the object is used nowhere else
        void other(uint x) { if (isObj(x)) ok = false; }
        foreach (rj; 0 .. rpoList.n)
        {
            const bj = rpoList[rj];
            auto bb = &B[bj];
            for (uint p = bb.phiHead; p != none; p = phiNext[p])
                if (ins[p].op == Op.phi && (ins[p].fl & Flive))
                    foreach (k; 0 .. ins[p].b) other(phiops[ins[p].a + k]);
            void scan(uint v)
            {
                if (!(ins[v].fl & Flive)) return;
                if (ins[v].op == Op.store && bj == b && isObj(ins[v].a)) { other(ins[v].b); return; }
                pOperands(v, &other);
            }
            foreach (v; bb.first .. bb.last) if (blockOf[v] == bj) scan(v);
            for (uint h = bb.hoistHead; h != none; h = hoistNext[h]) scan(h);
            if (bj != b && (bb.term == Term.br || bb.term == Term.retv || bb.term == Term.sw)) { other(bb.cond); if (bb.retHi != none) other(bb.retHi); }
            if (!ok) break;
        }
        if (!ok) continue;
        // the stores in the block, in order (the last one of each element counts)
        uint[4] val = none;
        uint[4] last = none;
        void take(uint v)
        {
            auto i = &ins[v];
            if (!(i.fl & Flive) || i.op != Op.store || !isObj(i.a)) return;
            const off = cast(int)i.c;
            if (off < 0 || off % esz || off / esz >= n) { ok = false; return; }
            uint x = resolve(i.b);
            if (i.ty != fty)
            {   // a constant stored as an integer of the same size
                const ity = esz == 4 ? Ty.i32 : Ty.i64;
                if (i.ty != ity || !isConst(x)) { ok = false; return; }
                x = konst(fty, constVal(x));
            }
            val[off / esz] = x;
            last[off / esz] = v;
        }
        foreach (v; blk.first .. blk.last) if (blockOf[v] == b && !(ins[v].fl & Fhoisted)) take(v);
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) take(h);
        if (!ok) continue;
        foreach (k; 0 .. n) if (val[k] == none) ok = false;
        if (!ok) continue;
        // every store to it goes
        void drop(uint v)
        {
            auto i = &ins[v];
            if ((i.fl & Flive) && i.op == Op.store && isObj(i.a)) { i.op = Op.nop; i.fl = 0; }
        }
        foreach (v; blk.first .. blk.last) if (blockOf[v] == b && !(ins[v].fl & Fhoisted)) drop(v);
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) drop(h);
        foreach (k; 0 .. n) hfaRetVal[b * 4 + k] = val[k];
        any = true;
    }
    if (any)
    {   // count uses again: the new constants, the stores' address gone
        foreach (v; 0 .. ins.n) ins[v].fl &= cast(ushort) ~cast(int) Flive;
        dce();
    }
}

// ---------------------------------------------------------------- promotion of frame objects to SSA variables

/* A frame object in memory whose address is only used by loads, stores and copies, at constant
 * offsets, is made of slots (offset, type) that do not overlap: after inlining, the locals of a
 * caller that a callee reached through `this` or a `ref`, and the temporaries of the callee's
 * results. Each slot becomes an SSA variable (Braun et al. again, over the finished blocks): a
 * load is replaced by the value of its slot there, a store and a copy only define slots.
 *
 * Copies are memcpy, and words copied by a load whose only use is a store right after it (with
 * no other store, copy or call in between): aggregates are copied a word at a time. A word
 * copied between a promoted object and memory becomes loads or stores of the slots it holds.
 */
private struct PSlot { uint obj, off; ubyte ty; bool stored, soft; uint next; }
private struct PCopy { uint dobj, doff, sobj, soff, size, ld, st; }    // ld, st: a word copy, else none
private __gshared
{
    Vec!ubyte pState;       // per frame object: 0 not a candidate, 1 candidate
    Vec!uint pHead;         // per frame object: its slots, linked through PSlot.next, by offset
    Vec!uint pCount;
    Vec!PSlot pSlots;
    Vec!PCopy pCopies;
    Vec!bool pFilled;
    Vec!uint pUses;         // per instruction: number of uses
    Vec!uint pWide;         // the stores of doubles
    Vec!uint pPair;         // per instruction: the load of a word copy: the index in pCopies
}

private uint slotSize(ubyte ty) { return isFloat(ty) ? (ty == Ty.f32 ? 4 : 8) : 1u << (ty & 3); }

/** Between the load ld and the store st of a word copy, in one block: is any of the `size` bytes at
 * base + off written, or, if `reads`, read? With `all` accesses of candidates count too, otherwise
 * they are about to become variables.
 */
private bool pTouched(uint ld, uint st, uint base, int off, uint size, bool reads, bool all)
{
    foreach (v; ld + 1 .. st)
    {
        const i = &ins[v];
        if (i.op == Op.memcpy || i.op == Op.call) return true;
        if (i.op != Op.store && (i.op != Op.load || !reads)) continue;
        const a = resolve(i.a);
        int o;
        if (!all && pCand(pObjOf(a, o))) continue;
        if (mayAlias(base, off, size, a, cast(int)i.c, slotSize(i.ty))) return true;
    }
    return false;
}

/// Are the slots s and t the two halves of the 8 bytes at off?
private bool pHalves(uint s, uint t, uint off)
{
    return pSlots[s].off == off && pSlots[t].off == off + 4 && slotSize(pSlots[s].ty) == 4 && slotSize(pSlots[t].ty) == 4;
}

/// Did store() leave room for a second instruction after the store v of the block that ends at last?
private bool pHasRoom(uint v, uint last)
{
    return v + 1 < last && ins[v + 1].op == Op.nop && pPair[v + 1] == none;
}

/// The frame object v (resolved) is the address of, or none
private uint pObjOf(uint v, ref int off)
{
    off = 0;
    if (v == none) return none;
    auto i = &ins[v];
    int extra = 0;
    if (i.op == Op.add && i.ty == Ty.i64 && isConst(resolve(i.b)))
    {   // an address inside the object (of a member, kept in a register)
        const c = sconstVal(resolve(i.b), Ty.i64);
        if (c != cast(int)c || c < 0) return none;
        extra = cast(int)c;
        i = &ins[resolve(i.a)];
    }
    if (i.op != Op.frameaddr || i.c == outObj) return none;
    off = cast(int)i.a + extra;
    return i.c;
}

private bool pCand(uint o) { return o != none && o < pState.n && pState[o] != 0; }

private __gshared uint pEdits;         // changes of the slots, to see whether a round changed anything

/* Note an access of ty at off of obj; false if obj cannot be promoted. An integer slot may also be
 * read in part, from its low bytes, as long as no store writes that part only.
 *
 * Eight bytes that are also accessed as two halves (a struct of small fields that is passed or
 * copied as a word; x86-64: two floats in a register) are two slots of four bytes. A half that is
 * only known from the access of the whole is `soft`: an integer unless a float is accessed there.
 */
private bool pAccess(uint obj, long off, ubyte ty, bool store, bool soft = false)
{
    // (x86-64: the last float of an aggregate may be read or written as the low half of a double)
    if (ty == Ty.f64 && !a64 && off >= 0 && off + 4 == frameObjs[obj].size) return pAccess(obj, off, Ty.f32, store);
    if (off < 0 || off + slotSize(ty) > frameObjs[obj].size) return false;
    uint* link = &pHead[obj];
    uint prev = none;
    while (*link != none && pSlots[*link].off < off) { prev = *link; link = &pSlots[*link].next; }
    const at = *link != none && pSlots[*link].off == off ? *link : none;
    if (slotSize(ty) == 4)
    {
        const s = at != none ? at : prev;
        const sty = s != none ? pSlots[s].ty : Ty.none;
        if (((sty == Ty.f64 && !a64) || (sty == Ty.i64 && !kernNoHalves)) && off - pSlots[s].off < 8 && !(at != none && ty == Ty.i32 && sty == Ty.i64 && !store))
        {
            if ((off - pSlots[s].off) & 3 || (sty == Ty.f64 && ty != Ty.f32) || pCount[obj] >= 32) return false;
            pCount[obj]++; pEdits++;
            const ubyte half = sty == Ty.f64 ? Ty.f32 : Ty.i32;
            const hi = pSlots.push(PSlot(obj, pSlots[s].off + 4, half, pSlots[s].stored, half == Ty.i32, pSlots[s].next));
            pSlots[s].ty = half; pSlots[s].soft = half == Ty.i32; pSlots[s].next = hi;
            return pAccess(obj, off, ty, store, soft);
        }
    }
    else if ((ty == Ty.f64 && !a64) || (ty == Ty.i64 && !kernNoHalves))
    {
        const next = at != none ? pSlots[at].next : *link;
        const nextHalf = next != none && pSlots[next].off < off + 8;
        bool four(uint s) { return s != none && slotSize(pSlots[s].ty) == 4; }
        if (ty == Ty.f64 ? (at != none && pSlots[at].ty == Ty.f32) || (at == none && nextHalf)
                         : nextHalf || (four(at) && pSlots[at].stored))
        {
            const ubyte half = ty == Ty.f64 ? Ty.f32 : Ty.i32;
            return pAccess(obj, off, half, store, half == Ty.i32) && pAccess(obj, off + 4, half, store, half == Ty.i32);
        }
    }
    if (at != none)
    {
        auto sl = &pSlots[at];
        if (sl.ty == ty) { sl.stored |= store; sl.soft &= soft; return true; }
        if (slotSize(ty) == 4 && slotSize(sl.ty) == 4 && (sl.soft || soft))
        {
            if (sl.soft && !soft) { sl.ty = ty; sl.soft = false; pEdits++; }
            sl.stored |= store;
            return true;
        }
        if (isFloat(sl.ty) || isFloat(ty)) return false;
        if (slotSize(ty) < slotSize(sl.ty)) { sl.soft = false; return !store; }     // a part read
        if (sl.stored) return false;
        sl.ty = ty; sl.stored = store; sl.soft = soft; pEdits++;     // what was read in part so far is a part of this
        return true;
    }
    if (pCount[obj] >= 32) return false;
    pCount[obj]++; pEdits++;
    const slot = pSlots.push(PSlot(obj, cast(uint)off, ty, store, soft, *link));     // (link may point to where pSlots was)
    if (prev == none) pHead[obj] = slot;
    else pSlots[prev].next = slot;
    return true;
}
private __gshared bool kernNoHalves;     // DMD_KERN_NOHALVES=1: words are not split

private uint pFind(uint obj, uint off)
{
    for (uint s = pHead[obj]; s != none; s = pSlots[s].next)
        if (pSlots[s].off == off) return s;
    return none;
}

/// The operands of instruction v (not phis)
private void pOperands(uint v, scope void delegate(uint) nothrow f)
{
    const i = &ins[v];
    const op = i.op;
    if (op <= Op.globaddr || op == Op.tlsaddr || op == Op.trap || op == Op.callhi) return;
    if (op == Op.call)
    {
        const a = i.a, b = i.b, c = i.c;
        for (uint k = 0; k < b; k += 2) f(args[a + k]);
        if (!calls[c].sym) f(calls[c].target);
        return;
    }
    const a = i.a, b = i.b, c = i.c;
    f(a);
    if (hasB(op)) f(b);
    if (op == Op.sel) f(c);
}

/// The slots of obj in [off, off + size), at most max of them, which must lie inside; false if they do not
private bool pSlotsIn(uint obj, uint off, uint size, uint max, ref uint n, uint[] out_)
{
    n = 0;
    for (uint s = pHead[obj]; s != none; s = pSlots[s].next)
    {
        const sl = &pSlots[s];
        if (sl.off + slotSize(sl.ty) <= off || sl.off >= off + size) continue;
        if (sl.off < off || sl.off + slotSize(sl.ty) > off + size || n >= max) return false;
        out_[n++] = s;
    }
    return true;
}

private __gshared int pMax = -2, pSeq;

private __gshared bool promoteWhy;     // DMD_KERN_PROMOTEWHY=1: why objects are not promoted
private __gshared bool promoteLog;     // DMD_KERN_PROMOTELOG=1: the functions promoted

private void pKill(uint o, int line)
{
    if (o < pState.n && pState[o] && promoteWhy) printf("PROMOTE kill obj %u size %u at line %d\n", o, cast(uint)frameObjs[o].size, line);
    if (o < pState.n) pState[o] = 0;
}

bool promoteFrameObjects()
{
    const nobj = frameObjs.n;
    if (!nobj) return false;
    if (pMax == -2)
    {   // (bisecting: DMD_KERN_PROMOTEMAX=n promotes in the first n functions only, DMD_KERN_PROMOTELOG=1 names them)
        const m = getenv("DMD_KERN_PROMOTEMAX");
        pMax = m ? atoi(m) : -1;
        promoteWhy = getenv("DMD_KERN_PROMOTEWHY") !is null;
        kernNoHalves = getenv("DMD_KERN_NOHALVES") !is null;
        promoteLog = getenv("DMD_KERN_PROMOTELOG") !is null;
    }
    foreach (ri; 0 .. rpoList.n)
    {
        const b = &B[rpoList[ri]];
        if (b.term == Term.inv || b.hoistHead != none)
        {
            if (promoteWhy) printf("PROMOTE no: %s B%u %s\n", b.term == Term.inv ? "inv".ptr : "hoisted".ptr, rpoList[ri], funcsym_p.Sident.ptr);
            return false;
        }
    }
    pState.setLen(nobj); pHead.setLen(nobj); pCount.setLen(nobj);
    pSlots.n = 0; pCopies.n = 0; pWide.n = 0;
    bool any = false;
    foreach (k; 0 .. nobj)
    {
        const fo = &frameObjs[k];
        pHead[k] = none; pCount[k] = 0;
        pState[k] = fo.local && !fo.pinned && !fo.stackParam && fo.state == 0 && fo.size > 0;
        any |= pState[k] != 0;
    }
    if (!any) return false;
    // (the calls that are left, not those that were inlined)
    foreach (ri; 0 .. rpoList.n)
        foreach (v; B[rpoList[ri]].first .. B[rpoList[ri]].last)
            if (ins[v].op == Op.call)
            {
                const ci = &calls[ins[v].c];
                if (ci.hfaN && ci.hfaObj < nobj) pKill(ci.hfaObj, 3021);
            }

    // uses, and the word copies
    pUses.setLen(ins.n); pPair.setLen(ins.n);
    foreach (v; 0 .. ins.n) { pUses[v] = 0; pPair[v] = none; }
    void use(uint x) { x = resolve(x); if (x != none) pUses[x]++; }
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
            if (ins[p].op == Op.phi)
                foreach (k; 0 .. ins[p].b) use(phiops[ins[p].a + k]);
        foreach (v; blk.first .. blk.last) pOperands(v, &use);
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            use(blk.cond);
            if (blk.retHi != none) use(blk.retHi);
        }
    }
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        uint lastCall = none;
        foreach (v; blk.first .. blk.last)
        {
            const i = &ins[v];
            if (i.op == Op.call) { lastCall = v; continue; }
            if (i.op != Op.store) continue;
            const l = resolve(i.b);
            if (ins[l].op == Op.load && (!isFloat(ins[l].ty) || (ins[l].ty == Ty.f64 && !a64)) && ins[l].ty == i.ty && pUses[l] == 1 &&
                blockOf[l] == rpoList[ri] && l >= blk.first && l < v && (lastCall == none || lastCall < l) &&
                // (what is overwritten in between is loaded whole, and may have to be taken apart at the store)
                (slotSize(i.ty) < 8 || pHasRoom(v, blk.last) ||
                 !pTouched(l, v, resolve(ins[l].a), cast(int)ins[l].c, slotSize(i.ty), false, true)))
            {
                int soff, doff;
                const so = pObjOf(resolve(ins[l].a), soff), d = pObjOf(resolve(i.a), doff);
                if ((pCand(so) || pCand(d)) && so != d)
                {
                    pPair[l] = pCopies.push(PCopy(d, cast(uint)(doff + cast(int)i.c), so, cast(uint)(soff + cast(int)ins[l].c), slotSize(i.ty), l, v));
                    if (d != none && pCand(d) && (doff + cast(int)i.c < 0)) pKill(d, 3059);
                    if (so != none && pCand(so) && (soff + cast(int)ins[l].c < 0)) pKill(so, 3060);
                }
            }
        }
    }

    void reject(uint v)
    {
        int off;
        const o = pObjOf(resolve(v), off);
        if (o != none) pKill(o, 3070);
    }
    // what uses the addresses
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        for (uint p = blk.phiHead; p != none; p = phiNext[p])
            if (ins[p].op == Op.phi)
                foreach (k; 0 .. ins[p].b) reject(phiops[ins[p].a + k]);
        foreach (v; blk.first .. blk.last)
        {
            auto i = &ins[v];
            const op = i.op;
            int off;
            if (op == Op.load)
            {
                if (pPair[v] != none) continue;     // a word copy
                const o = pObjOf(resolve(i.a), off);
                if (pCand(o) && !pAccess(o, cast(long)off + cast(int)i.c, i.ty, false)) pKill(o, 3088);
                continue;
            }
            if (op == Op.store)
            {
                const val = resolve(i.b);
                if (pPair[val] != none && pCopies[pPair[val]].st == v) continue;
                reject(i.b);
                const o = pObjOf(resolve(i.a), off);
                if (pCand(o) && isConst(val) && (!isFloat(i.ty) || (i.ty == Ty.f64 && !a64)) && i.ty != Ty.i8)
                {   // a constant: its bytes go to the slots it covers, whatever they are
                    pPair[v] = pCopies.push(PCopy(o, cast(uint)(off + cast(int)i.c), none, 0, slotSize(i.ty), none, v));
                    if (off + cast(int)i.c < 0) pKill(o, 3100);
                    continue;
                }
                if (pCand(o))
                {
                    if (isFloat(i.ty) != isFloatVal(val) || (isFloat(i.ty) && ins[val].ty != i.ty) ||
                        !pAccess(o, cast(long)off + cast(int)i.c, i.ty, true)) pKill(o, 3106);
                    else if (slotSize(i.ty) == 8) pWide.push(v);
                }
                continue;
            }
            if (op == Op.memcpy)
            {
                int doff, soff;
                const d = pObjOf(resolve(i.a), doff), s = pObjOf(resolve(i.b), soff);
                if (d != none && s != none && doff >= 0 && soff >= 0)
                    pCopies.push(PCopy(d, doff, s, soff, i.c, none, none));
                else { reject(i.a); reject(i.b); }
                continue;
            }
            {   // an address inside an object: what uses it decides
                int aoff;
                if (op == Op.add && pObjOf(v, aoff) != none) continue;
            }
            pOperands(v, &reject);
        }
        if (blk.term == Term.br || blk.term == Term.retv || blk.term == Term.sw)
        {
            reject(blk.cond);
            if (blk.retHi != none) reject(blk.retHi);
        }
    }
    /* copies: both sides have the same slots over the bytes copied; until nothing changes, as a
     * slot given to one object may have to be given to the objects it is copied to or from
     */
    uint[32] t0, t1;
    foreach (round; 0 .. 10)
    {
        bool changed = false;
        foreach (ref c; pCopies[])
        {
            const dc = pCand(c.dobj), sc = c.sobj != none && pCand(c.sobj);
            if (!dc && !sc) continue;
            if (c.ld == none && c.st != none)
            {   // a constant stored
                uint n;
                if (c.doff + c.size > frameObjs[c.dobj].size || !pSlotsIn(c.dobj, c.doff, c.size, 32, n, t0[]))
                { pKill(c.dobj, 3142); changed = true; }
                continue;
            }
            if (c.ld != none)
            {   /* what is stored between the load and the store: only promoted objects, which
                 * nothing else reaches, and not the one the word is copied from
                 */
                bool ok = true;
                foreach (w; c.ld + 1 .. c.st)
                {
                    const wop = ins[w].op;
                    int woff;
                    if (wop == Op.load && dc && pObjOf(resolve(ins[w].a), woff) == c.dobj) { ok = false; break; }
                    if (wop != Op.store && wop != Op.memcpy) continue;
                    const wo = pObjOf(resolve(ins[w].a), woff);
                    if (!pCand(wo) || wo == c.sobj)
                    {
                        /* slots to a frame object: a store to another frame object, or to bytes of this one the
                         * copy does not write, cannot be reordered with what the copy writes
                         */
                        bool fine = false;
                        if (sc && !dc && wo != none && wo != c.sobj && c.dobj != none)
                        {
                            if (wo != c.dobj) fine = true;
                            else
                            {
                                const long ws = wop == Op.memcpy ? woff : woff + cast(long)cast(int)ins[w].c;
                                const long wz = wop == Op.memcpy ? ins[w].c : slotSize(ins[w].ty);
                                fine = ws + wz <= c.doff || ws >= cast(long)c.doff + c.size;
                            }
                        }
                        if (!fine) { ok = false; break; }
                    }
                }
                if (!ok)
                {
                    if (dc) pKill(c.dobj, 3161);
                    if (sc) pKill(c.sobj, 3162);
                    changed = true;
                    continue;
                }
            }
            if (c.ld == none && (!dc || !sc))
            {   // memcpy: both or neither
                pKill(c.dobj, 3169); pKill(c.sobj, 3169);
                changed = true;
                continue;
            }
            // (a word may run past the end of an object, over its padding)
            if (dc && (c.ld == none ? c.doff + c.size : c.doff + 1) > frameObjs[c.dobj].size) { pKill(c.dobj, 3174); changed = true; continue; }
            if (sc && (c.ld == none ? c.soff + c.size : c.soff + 1) > frameObjs[c.sobj].size) { pKill(c.sobj, 3175); changed = true; continue; }
            if (!dc || !sc)
            {   // a word between a promoted object and memory: at most two slots
                const o = dc ? c.dobj : c.sobj;
                uint n;
                if (!pSlotsIn(o, dc ? c.doff : c.soff, c.size, 2, n, t0[])) { pKill(o, 3180); changed = true; continue; }
                if (sc)
                {   /* every byte of the word that is in the object must be in a slot: those
                     * that no slot holds would not be written to memory
                     */
                    const fsz = frameObjs[c.sobj].size;
                    const inObj = c.soff + c.size <= fsz ? c.size : fsz - c.soff;
                    uint covered = 0;
                    foreach (k; 0 .. n) covered += slotSize(pSlots[t0[k]].ty);
                    if (!n && inObj == c.size)
                    {
                        if (!pAccess(c.sobj, c.soff, ins[c.st].ty, false)) { pKill(o, 3191); changed = true; continue; }
                        changed = true;
                        n = 1;
                    }
                    else if (covered != inObj)
                    {   /* bytes no access gave a slot (written only by a constant over a wider range, as the
                         * zeroing of a struct): slots of 4 bytes for them, if their offsets allow
                         */
                        bool done = (c.soff & 3) == 0 && (inObj & 3) == 0;
                        for (uint off = c.soff; done && off < c.soff + inObj; off += 4)
                        {
                            bool has = false;
                            foreach (k; 0 .. n)
                            {
                                const sl = pSlots[t0[k]];
                                if (sl.off <= off && off < sl.off + slotSize(sl.ty)) has = true;
                            }
                            if (!has && !pAccess(c.sobj, off, Ty.i32, false, true)) done = false;
                        }
                        pKill(o, 3195);
                        if (done) pState[o] = 1;    // (looked at again with the new slots)
                        changed = true; continue;
                    }
                }
                const mem = &ins[dc ? c.ld : c.st];
                if (n == 2 && !pHalves(t0[0], t0[1], dc ? c.doff : c.soff) &&
                    pTouched(c.ld, c.st, resolve(mem.a), cast(int)mem.c, c.size, sc, true))
                { pKill(o, 3190); changed = true; continue; }       // (only halves can be put together or taken apart)
                if (sc && n)
                {   // stored where the load was: the address must be there already
                    const a = resolve(ins[c.st].a);
                    if (!isVirtual(ins[a].op) && blockOf[a] == blockOf[c.ld] && a > c.ld) { pKill(o, 3200); changed = true; }
                }
                continue;
            }
            foreach (dir; 0 .. 2)
            {
                const from = dir ? c.dobj : c.sobj, to = dir ? c.sobj : c.dobj;
                const foff = dir ? c.doff : c.soff, toff = dir ? c.soff : c.doff;
                uint n;
                if (!pSlotsIn(from, foff, c.size, 32, n, t0[]))
                { pKill(from, 3210); pKill(to, 3210); changed = true; break; }
                foreach (k; 0 .. n)
                {
                    const sl = pSlots[t0[k]];
                    const n0 = pEdits;
                    if (!pAccess(to, sl.off - foff + toff, sl.ty, true, sl.soft)) { pKill(from, 3215); pKill(to, 3215); changed = true; break; }
                    if (pEdits != n0) changed = true;
                }
                if (!pState[from]) break;
            }
        }
        // a word or double stored to two slots takes two instructions
        foreach (v; pWide[])
        {
            int off;
            const o = pObjOf(resolve(ins[v].a), off);
            if (!pCand(o) || (v + 1 < ins.n && blockOf[v + 1] == blockOf[v] && ins[v + 1].op == Op.nop)) continue;
            const s = pFind(o, off + cast(int)ins[v].c);
            if (s == none || slotSize(pSlots[s].ty) != 8) { pKill(o, 3240); changed = true; }
        }
        // slots of an object must not overlap
        foreach (k; 0 .. nobj)
        {
            if (!pState[k]) continue;
            for (uint s = pHead[k]; s != none && pSlots[s].next != none; s = pSlots[s].next)
                if (pSlots[s].off + slotSize(pSlots[s].ty) > pSlots[pSlots[s].next].off) { pKill(k, 3226); changed = true; break; }
        }
        if (!changed) break;
        if (round == 9) return false;
    }
    if (kernDump)
        foreach (k; 0 .. nobj)
        {
            fprintf(stderr, "PROMOTE obj %u: %s, size %u,", k, pState[k] ? "yes".ptr : "no".ptr, frameObjs[k].size);
            for (uint s = pHead[k]; s != none; s = pSlots[s].next) fprintf(stderr, " %u:t%u", pSlots[s].off, pSlots[s].ty);
            fprintf(stderr, "\n");
        }
    // variables: one per slot of a promoted object
    uint nv = 0;
    foreach (s; 0 .. pSlots.n)
        if (pState[pSlots[s].obj]) nv++;
    if (!nv) return false;
    // (pCount is reused: per slot, its variable)
    pCount.setLen(pSlots.n > nobj ? pSlots.n : nobj);
    varTy.setLen(nv);
    nv = 0;
    foreach (s; 0 .. pSlots.n)
    {
        if (!pState[pSlots[s].obj]) { pCount[s] = none; continue; }
        pCount[s] = nv;
        varTy[nv++] = pSlots[s].ty;
    }
    if (pMax >= 0 && pSeq >= pMax) return false;
    if (promoteLog) printf("PROMOTE %d %s\n", pSeq, funcsym_p.Sident.ptr);
    pSeq++;
    nvar = nv;
    const nb = B.n;
    curdef.setLen(nb * nv);
    memset(curdef.p, 0xFF, nb * nv * 4);
    pFilled.setLen(nb);
    foreach (bi; 0 .. nb)
    {
        pFilled[bi] = !B[bi].reach;
        if (B[bi].reach) B[bi].sealed = false;
        else foreach (k; 0 .. nv) curdef[bi * nv + k] = konst(varTy[k], 0);
    }
    bool allPredsFilled(uint b)
    {
        for (uint e = B[b].predHead; e != none; e = edges[e].next)
            if (!pFilled[edges[e].from]) return false;
        return true;
    }
    uint var(uint obj, uint off) { const s = pFind(obj, off); assert(s != none); return pCount[s]; }
    void kill(uint v) { auto i = &ins[v]; i.op = Op.nop; i.a = i.b = i.c = 0; i.fl = 0; }
    /// the value of a store of ty as a load of ty gives it back
    uint asLoaded(uint v, uint val, ubyte ty)
    {
        if (storedAsLoaded(val, ty)) { kill(v); return val; }
        if (isConst(val))
        {
            const bits = slotSize(ty) * 8;
            kill(v);
            return konst(ty, bits >= 64 ? constVal(val) : constVal(val) & ((1UL << bits) - 1));
        }
        auto i = &ins[v];   // the bits stored, the rest clear
        i.op = Op.zext; i.a = val; i.b = 0; i.c = slotSize(ty) * 8; i.ty = ty == Ty.i32 ? Ty.i64 : Ty.i32; i.fl = 0;
        return v;
    }
    const save = cur;
    foreach (ri; 0 .. rpoList.n)
    {
        const b = rpoList[ri];
        cur = b;
        if (!B[b].sealed && allPredsFilled(b)) sealBlock(b);
        foreach (v; B[b].first .. B[b].last)
        {
            const op = ins[v].op;
            int off;
            if ((op == Op.load || op == Op.nop) && pPair[v] != none && pCopies[pPair[v]].st == v && pCopies[pPair[v]].ld != none)
            {   // where a word copied from memory was stored: its slots, loaded at the load and here
                auto c = pCopies[pPair[v]];
                uint n;
                pSlotsIn(c.dobj, c.doff, c.size, 2, n, t0[]);
                if (n >= 1) writeVar(pCount[t0[0]], b, c.ld);
                if (n >= 2) writeVar(pCount[t0[1]], b, v);
                continue;
            }
            if (op == Op.load)
            {
                if (pPair[v] != none)
                {
                    auto c = pCopies[pPair[v]];
                    const dc = pCand(c.dobj), sc = pCand(c.sobj);
                    if (dc && !sc)
                    {   // memory to slots: loads of them, here and at the store
                        uint n;
                        pSlotsIn(c.dobj, c.doff, c.size, 2, n, t0[]);
                        uint[2] at = [c.ld, c.st];
                        const base = ins[c.ld].a, epoch = ins[c.ld].b, off0 = ins[c.ld].c;
                        if (n >= 2 && pTouched(c.ld, c.st, resolve(base), cast(int)off0, c.size, false, false))
                        {   // overwritten before the store: loaded whole here, taken apart there
                            ins[v].ty = Ty.i64;
                            continue;
                        }
                        foreach (k; 0 .. 2)
                        {
                            auto i = &ins[at[k]];
                            if (k >= n) { kill(at[k]); continue; }
                            const sl = pSlots[t0[k]];
                            i.op = Op.load; i.ty = sl.ty; i.a = base; i.b = epoch; i.c = off0 + (sl.off - c.doff); i.fl = Fpinned;
                        }
                        pPair[c.st] = pPair[v];     // (the slots are defined where the word was stored)
                    }
                    else if (sc && !dc)
                    {   /* slots to memory: stores of them at the store. Without room for two there,
                         * one is here if nothing in between can tell, else the word is put together
                         */
                        uint n;
                        pSlotsIn(c.sobj, c.soff, c.size, 2, n, t0[]);
                        uint[2] at = [c.ld, c.st];
                        const base = ins[c.st].a, off0 = ins[c.st].c;
                        uint[2] vals;
                        foreach (k; 0 .. n) vals[k] = readVar(pCount[t0[k]], b);
                        if (n == 1) at = [c.st, c.ld];
                        else if (n == 2 && pTouched(c.ld, c.st, resolve(base), cast(int)off0, c.size, true, false))
                        {
                            if (pHasRoom(c.st, B[b].last)) { kill(c.ld); at = [c.st, c.st + 1]; }
                            else
                            {
                                assert(pHalves(t0[0], t0[1], c.soff));
                                ins[v] = Ins(Op.ipair, Ty.i64, 0, vals[0], vals[1], 0);
                                ins[c.st].ty = Ty.i64;
                                continue;
                            }
                        }
                        foreach (k; 0 .. 2)
                        {
                            auto i = &ins[at[k]];
                            if (k >= n) { kill(at[k]); continue; }
                            const sl = pSlots[t0[k]];
                            i.op = Op.store; i.ty = sl.ty; i.a = base; i.b = vals[k]; i.c = off0 + (sl.off - c.soff); i.fl = Fpinned;
                        }
                    }
                    else if (dc && sc)
                        kill(v);    // done at the store
                    continue;
                }
                const o = pObjOf(resolve(ins[v].a), off);
                if (!pCand(o)) continue;
                const sl = pFind(o, off + cast(int)ins[v].c);
                const x = readVar(pCount[sl], b);
                if (ins[v].ty == Ty.f64 && pSlots[sl].ty == Ty.f32)
                {   // two floats
                    const y = pSlots[sl].off + 4 == frameObjs[o].size ? konst(Ty.f32, 0) : readVar(var(o, pSlots[sl].off + 4), b);
                    auto i = &ins[v];
                    i.op = Op.fpair; i.a = x; i.b = y; i.c = 0; i.fl = 0;
                    continue;
                }
                if (ins[v].ty == Ty.i64 && slotSize(pSlots[sl].ty) == 4)
                {   // two halves
                    const y = readVar(var(o, pSlots[sl].off + 4), b);
                    auto i = &ins[v];
                    i.op = Op.ipair; i.a = x; i.b = y; i.c = 0; i.fl = 0;
                    continue;
                }
                auto i = &ins[v];
                if (pSlots[sl].ty != i.ty)
                {   // the low bytes of the slot, as a load of them gives them
                    const bits = slotSize(i.ty) * 8;
                    i.op = Op.zext; i.a = x; i.b = 0; i.c = bits; i.ty = i.ty == Ty.i32 ? Ty.i64 : Ty.i32; i.fl = 0;
                }
                else
                { i.op = Op.copy; i.a = x; i.b = 0; i.c = 0; i.fl = 0; }
            }
            else if (op == Op.store)
            {
                const val = resolve(ins[v].b);
                if (val < pPair.n && pPair[val] != none && pCopies[pPair[val]].st == v)
                {
                    auto c = pCopies[pPair[val]];
                    const dc = pCand(c.dobj), sc = pCand(c.sobj);
                    if (dc && sc)
                    {
                        uint n;
                        pSlotsIn(c.sobj, c.soff, c.size, 32, n, t0[]);
                        foreach (k; 0 .. n) t1[k] = readVar(pCount[t0[k]], b);
                        foreach (k; 0 .. n) writeVar(var(c.dobj, pSlots[t0[k]].off - c.soff + c.doff), b, t1[k]);
                        kill(v);
                    }
                    else if (dc)
                    {   // two slots of a word loaded whole
                        uint n;
                        pSlotsIn(c.dobj, c.doff, c.size, 2, n, t0[]);
                        assert(n == 2 && pHalves(t0[0], t0[1], c.doff));
                        const f1 = isFloat(pSlots[t0[0]].ty), f2 = isFloat(pSlots[t0[1]].ty);
                        const c32 = konst(Ty.i64, 32);
                        ins[v] = f1 ? Ins(Op.flow, Ty.f32, 0, val, 0, 0) : Ins(Op.zext, Ty.i64, 0, val, 0, 32);
                        ins[v + 1] = f2 ? Ins(Op.fhigh, Ty.f32, 0, val, 0, 0) : Ins(Op.shr, Ty.i64, 0, val, c32, 0);
                        writeVar(pCount[t0[0]], b, v); writeVar(pCount[t0[1]], b, v + 1);
                    }
                    continue;
                }
                if (pPair[v] != none)
                {   // a constant: the bytes of each slot it covers
                    auto c = pCopies[pPair[v]];
                    if (!pCand(c.dobj)) continue;
                    uint n;
                    pSlotsIn(c.dobj, c.doff, c.size, 32, n, t0[]);
                    const x = constVal(val);
                    foreach (k; 0 .. n)
                    {
                        const sl = pSlots[t0[k]];
                        const sh = (sl.off - c.doff) * 8, bits = slotSize(sl.ty) * 8;
                        ulong y = x >> sh;
                        if (bits < 64) y &= (1UL << bits) - 1;
                        writeVar(pCount[t0[k]], b, konst(sl.ty, y));
                    }
                    kill(v);
                    continue;
                }
                const o = pObjOf(resolve(ins[v].a), off);
                if (!pCand(o)) continue;
                const k = var(o, off + cast(int)ins[v].c);
                if (ins[v].ty == Ty.f64 && varTy[k] == Ty.f32)
                {   // two floats: the second half is made where store() left room
                    const o2 = off + cast(int)ins[v].c + 4;
                    const k2 = o2 == frameObjs[o].size ? none : var(o, o2);
                    if (ins[val].op == Op.fpair)
                    {
                        writeVar(k, b, resolve(ins[val].a));
                        if (k2 != none) writeVar(k2, b, resolve(ins[val].b));
                        kill(v);
                        continue;
                    }
                    ins[v] = Ins(Op.flow, Ty.f32, 0, val, 0, 0);
                    writeVar(k, b, v);
                    if (k2 == none) continue;
                    ins[v + 1] = Ins(Op.fhigh, Ty.f32, 0, val, 0, 0);
                    writeVar(k2, b, v + 1);
                    continue;
                }
                if (ins[v].ty == Ty.i64 && slotSize(varTy[k]) == 4)
                {
                    const k2 = var(o, off + cast(int)ins[v].c + 4);
                    const f1 = isFloat(varTy[k]), f2 = isFloat(varTy[k2]);
                    if (ins[val].op == Op.ipair && isFloatVal(resolve(ins[val].a)) == f1 && isFloatVal(resolve(ins[val].b)) == f2)
                    {
                        writeVar(k, b, resolve(ins[val].a)); writeVar(k2, b, resolve(ins[val].b));
                        kill(v);
                        continue;
                    }
                    const c32 = konst(Ty.i64, 32);
                    ins[v] = f1 ? Ins(Op.flow, Ty.f32, 0, val, 0, 0) : Ins(Op.zext, Ty.i64, 0, val, 0, 32);
                    ins[v + 1] = f2 ? Ins(Op.fhigh, Ty.f32, 0, val, 0, 0) : Ins(Op.shr, Ty.i64, 0, val, c32, 0);
                    writeVar(k, b, v); writeVar(k2, b, v + 1);
                    continue;
                }
                writeVar(k, b, asLoaded(v, val, ins[v].ty));
            }
            else if (op == Op.memcpy)
            {
                int doff, soff;
                const d = pObjOf(resolve(ins[v].a), doff), s = pObjOf(resolve(ins[v].b), soff);
                if (!pCand(d)) continue;
                uint n;
                pSlotsIn(s, soff, ins[v].c, 32, n, t0[]);
                foreach (k; 0 .. n) t1[k] = readVar(pCount[t0[k]], b);
                foreach (k; 0 .. n) writeVar(var(d, pSlots[t0[k]].off - soff + doff), b, t1[k]);
                kill(v);
            }
        }
        pFilled[b] = true;
        foreach (k; 0 .. nsuccs(B[b]))
        {
            const sb = succ(B[b], k);
            if (!B[sb].sealed && allPredsFilled(sb)) sealBlock(sb);
        }
    }
    cur = save;
    foreach (bi; 0 .. nb) B[bi].sealed = true;
    return true;
}
