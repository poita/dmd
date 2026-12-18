/**
 * Backend kernel: inline expansion of calls on the SSA form.
 *
 * The optimized SSA form of a small function is kept (`saveBody`). A call of it in a
 * function built later is replaced by a copy of that body (`inlineCalls`): the block of
 * the call is split behind the call, the blocks of the body come between the two halves,
 * the registers the body reads its parameters from become the values the call passes in
 * them, and what the body returns becomes the value of the call.
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/backend/kern/inl.d, backend/kern/inl.d)
 */

module dmd.backend.kern.inl;

import core.stdc.string : memcpy;
import core.stdc.stdio : printf;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.global;
import dmd.backend.mem : mem_fmalloc;
import dmd.backend.code;
import dmd.backend.symbol;
import dmd.backend.ty;
import dmd.backend.type;

import dmd.backend.kern.ssa;
import dmd.backend.kern.lower;

nothrow:

__gshared uint inlineMaxIns = 64;    // instructions of a body that is kept (DMD_KERN_INLMAXINS)
enum uint inlineMaxBlocks = 12;
__gshared uint inlineMaxLeafBlocks = 24; // blocks of a kept body that makes no calls but to report a failure (DMD_KERN_INLLEAFBLOCKS)
enum uint inlineMaxObjs = 8;
__gshared uint inlineMaxLeaf = 256;      // instructions of a kept body that makes no calls but to report a failure (DMD_KERN_INLLEAF)
__gshared uint inlineMaxStraight = 256; // instructions of a kept body that is one block without calls (DMD_KERN_INLSTRAIGHT)
private __gshared bool inlLimitsRead;
private void readInlLimits()
{
    import core.stdc.stdlib : getenv, atoi;
    inlLimitsRead = true;
    if (auto e = getenv("DMD_KERN_INLLEAF")) inlineMaxLeaf = atoi(e);
    if (auto e = getenv("DMD_KERN_INLSTRAIGHT")) inlineMaxStraight = atoi(e);
    if (auto e = getenv("DMD_KERN_INLLEAFBLOCKS")) inlineMaxLeafBlocks = atoi(e);
    if (auto e = getenv("DMD_KERN_INLMAXINS")) inlineMaxIns = atoi(e);
}
enum uint inlineBudget = 1500;      // instructions added to one function

/// A block of a kept body
struct SBlk
{
    uint first, n;          // its instructions in SavedBody.ins: phis first
    uint pred, npred;       // its predecessors in SavedBody.preds, in the order of the operands of its phis
    Term term;
    uint cond, retHi;       // indices in SavedBody.ins, or none
    uint s0, s1;            // blocks; sw: first index in SavedBody.swsucc, count
    uint memEpoch;
    ubyte retHfaN, retHfaEsz;   // retv: cond is the address of that many floating point values of that size, returned in registers
}

struct SObj { uint size, alignment; bool pinned; int inOff = -1; }    // inOff: a parameter on the stack, its offset among the arguments

/// The optimized SSA form of a function, with everything numbered from 0
struct SavedBody
{
    bool used;              // expanded at least once (statistics)
    bool ahead;
    Ins* ins; uint nins;    // operands are indices in ins; frameaddr: c is an index in objs
    SBlk* blks; uint nblk;  // block 0 is the entry
    uint* preds;
    uint* phiops;
    uint* args;
    CallInfo* calls; uint ncalls;
    uint* swsucc; long* swval;
    SObj* objs; uint nobjs;
    uint maxOutArgs;
    uint cost;
    ubyte retReg1, retReg2;
    bool hasCalls;
    uint objGen;            // refers to a static symbol of the object file with this number, else 0
}

/// The number of the object file being written: a static symbol can only be referred to from its own
__gshared uint kernObjGen = 1;

__gshared
{
    private bool usesStatic;
    private Vec!uint num;           // per instruction of the function: its number in the body, or none
    private Vec!uint vmap;          // per instruction of the body: the value in the function inlined into
    private Vec!uint bmap;
    private Vec!uint omap;
    private Vec!uint stackArgs;     // (store or copy, object of the body, offset in it) of the arguments on the stack of a call
    private Vec!uint tmp, tmp2;
    private Vec!uint chain, heads, eoff;
    ulong statInlined, statKept, statRejected, statUsed, statAheadKept, statAheadUsed;
    public bool kernAhead;
    bool kernNoInline;
}

private T* alloc(T)(size_t n) { return cast(T*)mem_fmalloc((n ? n : 1) * T.sizeof); }

/// Which fields of an instruction are values
private bool aIsValue(Op op)
{
    switch (op)
    {
        case Op.nop: case Op.konst: case Op.param: case Op.ehreg: case Op.kreg: case Op.greg: case Op.phi:
        case Op.frameaddr: case Op.globaddr: case Op.call: case Op.tlsaddr: case Op.trap:
            return false;
        default:
            return true;
    }
}

/**
 * Keep the SSA form of the function just optimized (after dce(), before code is generated
 * for it), if it is one that calls of are worth expanding.
 */
void saveBody(Symbol* sfunc)
{
    if (!inlLimitsRead) readInlLimits();
    const(char)* why = saveBody2(sfunc);
    if (why && inlLog) printf("INL body of %s not kept: %s\n", sfunc.Sident.ptr, why);
}

__gshared bool inlLog;

private const(char)* saveBody2(Symbol* sfunc)
{
    auto f = sfunc.Sfunc;
    f.Fkernbody = null;
    if (kernNoInline || !(f.Fflags & Finline) || (config.flags & CFGnoinlines))
        return "not marked";
    auto t = sfunc.Stype;
    if ((t.Tflags & (TF.fixed | TF.prototype)) != (TF.fixed | TF.prototype) || (t.Tty & mTYimport))
        return "prototype";
    if (frameAnchor != none) return "frame anchor";
    if (rpoList.n == 0 || rpoList[0] != entry) return "entry block";
    /* A block that only follows another is kept as part of it: `chain` gives for each block
     * (by its position in rpoList) the block of the body it goes in, `heads` the first block
     * of each of those
     */
    chain.setLen(rpoList.n); heads.n = 0;
    static bool follows(uint bi)
    {
        if (bi == entry) return false;
        uint p = none, n = 0;
        for (uint e = B[bi].predHead; e != none; e = edges[e].next)
            if (B[edges[e].from].reach) { p = edges[e].from; n++; }
        if (n != 1 || p == bi || B[p].term != Term.jmp) return false;
        for (uint ph = B[bi].phiHead; ph != none; ph = phiNext[ph])
            if (ins[ph].op == Op.phi && (ins[ph].fl & Flive)) return false;
        return true;
    }
    foreach (ri; 0 .. rpoList.n) chain[ri] = none;
    foreach (ri; 0 .. rpoList.n)
    {
        if (follows(rpoList[ri])) continue;
        const c = heads.push(ri);
        for (uint x = rpoList[ri]; ; )
        {
            chain[B[x].rpo] = c;
            if (B[x].term != Term.jmp || !follows(B[x].s0)) break;
            x = B[x].s0;
        }
    }
    foreach (ri; 0 .. rpoList.n) if (chain[ri] == none) return "block order";
    if (heads.n > inlineMaxLeafBlocks) return "blocks";

    {   // a quick look first: most bodies that are too long are much too long
        uint nreal = 0;
        foreach (ri; 0 .. rpoList.n)
        {
            auto blk = &B[rpoList[ri]];
            foreach (v; blk.first .. blk.last)
            {
                const op = ins[v].op;
                if (op > Op.globaddr && op != Op.tlsaddr && (ins[v].fl & Flive) && ++nreal > (inlineMaxStraight > inlineMaxLeaf ? inlineMaxStraight : inlineMaxLeaf)) return "cost";
            }
        }
    }
    // number the instructions, block by block
    num.setLen(ins.n);
    foreach (k; 0 .. ins.n) num[k] = none;
    tmp.n = 0;                  // the instructions in order
    uint cost = 0, nphiops = 0, nargs = 0, ncalls = 0, nsw = 0, npreds = 0, nret = 0;
    bool hasCalls = false;
    bool tlsCalls = false;
    uint coldCalls = 0;         // calls in blocks that do not return
    bool bad = false;
    usesStatic = false;
    void take(uint v)
    {
        auto i = &ins[v];
        if (!(i.fl & Flive) || i.op == Op.copy || i.op == Op.nop || num[v] != none) return;
        switch (i.op)
        {
            case Op.ehreg: case Op.kreg: case Op.greg: bad = true; return;
            case Op.konst: case Op.param: break;
            case Op.globaddr: case Op.tlsaddr:
            {   // a static cannot be reached from another object file
                const sc = (cast(Symbol*)cast(size_t)(i.b | (cast(ulong)i.c << 32))).Sclass;
                if (sc == SC.locstat || sc == SC.static_) usesStatic = true;
                if (i.op == Op.tlsaddr) { cost++; hasCalls = true; tlsCalls = true; }     // (the address comes from a call)
                break;
            }
            case Op.frameaddr:
                if (i.c != outObj && i.c >= frameObjs.n) { bad = true; return; }
                break;
            case Op.phi: break;
            case Op.call:
                if (calls[i.c].variadic) { bad = true; return; }
                if (calls[i.c].sym)
                {
                    const sc = (cast(Symbol*)calls[i.c].sym).Sclass;
                    if (sc == SC.locstat || sc == SC.static_) usesStatic = true;
                }
                nargs += i.b; ncalls++; hasCalls = true; cost += 3;
                break;
            default: cost++; break;
        }
        num[v] = tmp.push(v);
    }
    // constants and addresses belong to no place: they come first
    foreach (ri; 0 .. rpoList.n)
    {
        auto blk = &B[rpoList[ri]];
        foreach (v; blk.first .. blk.last)
            if (isVirtual(ins[v].op)) take(v);
    }
    foreach (v; 0 .. ins.n)
        if (isVirtual(ins[v].op) && (ins[v].fl & Flive) && num[v] == none) take(v);
    const nvirt = tmp.n;
    tmp2.n = 0;                 // per block of the body: first, count, last block, stores and clobbers
    eoff.setLen(nvirt);         // per instruction: the stores and clobbers of the blocks before its own in the body's block
    foreach (k; 0 .. nvirt) eoff[k] = 0;
    foreach (c; 0 .. heads.n)
    {
        const first = tmp.n;
        const calls0 = ncalls;
        uint epoch = 0, bi = rpoList[heads[c]];
        for (uint e = B[bi].predHead; e != none; e = edges[e].next)
            if (B[edges[e].from].reach) npreds++;
        for (;;)
        {
            auto blk = &B[bi];
            const n0 = tmp.n;
            for (uint p = blk.phiHead; p != none; p = phiNext[p])
                if (ins[p].op == Op.phi && (ins[p].fl & Flive)) { take(p); nphiops += ins[p].b; }
            foreach (v; blk.first .. blk.last)
            {
                const op = ins[v].op;
                if (op == Op.phi || (ins[v].fl & Fhoisted) || blockOf[v] != bi) continue;
                take(v);
            }
            // what was moved to the block follows its own instructions, as in the layout
            for (uint v = blk.hoistHead; v != none; v = hoistNext[v]) take(v);
            foreach (k; n0 .. tmp.n) eoff.push(epoch);
            epoch += blk.memEpoch;
            if (blk.term != Term.jmp || chain[B[blk.s0].rpo] != c || blk.s0 == rpoList[heads[c]]) break;
            bi = blk.s0;
        }
        auto blk = &B[bi];
        tmp2.push(first); tmp2.push(tmp.n - first); tmp2.push(bi); tmp2.push(epoch);
        switch (blk.term)
        {
            case Term.jmp: case Term.br: case Term.exit: break;
            case Term.ret: case Term.retv:
                nret++;
                break;
            case Term.sw: nsw += blk.s1; break;
            default: bad = true; break;
        }
        if (bad) return "instruction";
        if (blk.term == Term.exit) coldCalls += ncalls - calls0;     // (the call that reports a failed check)
        if (cost > (ncalls == coldCalls && !tlsCalls ? (heads.n == 1 ? inlineMaxStraight : inlineMaxLeaf) : inlineMaxIns)) return "cost";
    }
    if (bad) return "instruction"; if (!nret) return "no return";
    if (heads.n > inlineMaxBlocks && !(ncalls == coldCalls && !tlsCalls)) return "blocks";
    // every operand must have a number: a value that is not live would have none
    uint operand(uint v)
    {
        v = resolve(v);
        if (v == none || num[v] == none) { bad = true; return 0; }
        return num[v];
    }

    auto sb = alloc!SavedBody(1);
    *sb = SavedBody.init;
    sb.objGen = usesStatic ? kernObjGen : 0;
    sb.nins = tmp.n; sb.ins = alloc!Ins(tmp.n);
    sb.nblk = heads.n; sb.blks = alloc!SBlk(heads.n);
    sb.preds = alloc!uint(npreds);
    sb.phiops = alloc!uint(nphiops);
    sb.args = alloc!uint(nargs);
    sb.calls = alloc!CallInfo(ncalls); sb.ncalls = ncalls;
    sb.swsucc = alloc!uint(nsw); sb.swval = alloc!long(nsw);
    sb.maxOutArgs = maxOutArgs;
    sb.retReg1 = retReg1; sb.retReg2 = retReg2;
    sb.hasCalls = hasCalls;
    sb.cost = cost;
    // the frame objects it uses
    omap.setLen(frameObjs.n);
    foreach (k; 0 .. frameObjs.n) omap[k] = none;
    uint nobjs = 0;
    foreach (k; 0 .. nvirt)
    {
        auto i = &ins[tmp[k]];
        if (i.op == Op.frameaddr && i.c != outObj && omap[i.c] == none) omap[i.c] = nobjs++;
    }
    if (nobjs > inlineMaxObjs) return "frame objects";
    sb.objs = alloc!SObj(nobjs); sb.nobjs = nobjs;
    foreach (k; 0 .. frameObjs.n)
        if (omap[k] != none)
        {   // (a parameter on the stack is a local of the caller, which the stores of the argument write)
            const fo = &frameObjs[k];
            sb.objs[omap[k]] = fo.stackParam ? SObj(fo.size, fo.alignment, false, fo.offset) : SObj(fo.size, fo.alignment, fo.pinned);
        }

    uint pp = 0, pa = 0, pc = 0, ps = 0, pe = 0;
    foreach (ri; 0 .. heads.n)
    {
        auto blk = &B[tmp2[4 * ri + 2]];        // the last of its blocks
        auto s = &sb.blks[ri];
        *s = SBlk.init;
        s.first = tmp2[4 * ri]; s.n = tmp2[4 * ri + 1];
        s.term = blk.term; s.memEpoch = tmp2[4 * ri + 3];
        s.cond = none; s.retHi = none;
        s.pred = pe;
        for (uint e = B[rpoList[heads[ri]]].predHead; e != none; e = edges[e].next)
            if (B[edges[e].from].reach) sb.preds[pe++] = chain[B[edges[e].from].rpo];
        s.npred = pe - s.pred;
        final switch (blk.term)
        {
            case Term.jmp: s.s0 = chain[B[blk.s0].rpo]; break;
            case Term.br: s.cond = operand(blk.cond); s.s0 = chain[B[blk.s0].rpo]; s.s1 = chain[B[blk.s1].rpo]; break;
            case Term.retv:
                s.cond = operand(blk.cond);
                if (blk.retHi != none) s.retHi = operand(blk.retHi);
                s.retHfaN = blk.retHfaN; s.retHfaEsz = blk.retHfaEsz;
                break;
            case Term.sw:
                s.cond = operand(blk.cond);
                s.s0 = ps; s.s1 = blk.s1;
                foreach (k; 0 .. blk.s1) { sb.swsucc[ps] = chain[B[swsucc[blk.s0 + k]].rpo]; sb.swval[ps] = swval[blk.s0 + k]; ps++; }
                break;
            case Term.ret: case Term.exit: break;
            case Term.none: case Term.inv: assert(0);
        }
    }
    foreach (k; 0 .. tmp.n)
    {
        const v = tmp[k];
        Ins i = ins[v];
        i.fl &= Fpinned;
        switch (i.op)
        {
            case Op.frameaddr:
                if (i.c != outObj) i.c = omap[i.c];
                break;
            case Op.phi:
            {
                // only the operands that come from blocks that can be reached
                const first = pp;
                uint n = 0;
                for (uint e = B[blockOf[v]].predHead; e != none; e = edges[e].next, n++)
                    if (B[edges[e].from].reach) sb.phiops[pp++] = operand(phiops[i.a + n]);
                i.a = first; i.b = pp - first;
                break;
            }
            case Op.call:
            {
                const first = pa;
                for (uint n = 0; n < i.b; n += 2)
                {
                    sb.args[pa++] = operand(args[i.a + n]);
                    sb.args[pa++] = args[i.a + n + 1];
                }
                i.a = first;
                sb.calls[pc] = calls[i.c];
                sb.calls[pc].epoch += eoff[k];
                if (sb.calls[pc].hfaN)
                {   // the temporary its result is stored to
                    const o = sb.calls[pc].hfaObj;
                    if (o >= frameObjs.n || omap[o] == none) bad = true;
                    else sb.calls[pc].hfaObj = omap[o];
                }
                if (!sb.calls[pc].sym) sb.calls[pc].target = operand(sb.calls[pc].target);
                i.c = pc++;
                break;
            }
            case Op.sel:
                i.a = operand(i.a); i.b = operand(i.b); i.c = operand(i.c);
                break;
            case Op.load:
                i.a = operand(i.a);
                i.b += eoff[k];
                break;
            default:
                if (aIsValue(i.op))
                {
                    i.a = operand(i.a);
                    if (hasB(i.op)) i.b = operand(i.b);
                }
                break;
        }
        sb.ins[k] = i;
    }
    if (bad) return "operand";
    f.Fkernbody = sb;
    statKept++; sb.ahead = kernAhead; if (kernAhead) statAheadKept++;
    return null;
}

/// Can caller value v stand for a value of type ty of the body?
private bool fits(uint v, ubyte ty)
{
    auto i = &ins[v];
    if (ty == Ty.none) return false;
    if (isFloat(ty)) return isFloatVal(v) && i.ty == ty;
    if (isFloatVal(v)) return false;
    if (i.op == Op.cmp || i.op == Op.fcmp) return true;     // 0 or 1
    return tyBytes(i.ty) >= tyBytes(ty);
}

/**
 * Expand the calls of the function being built whose bodies are kept. To be called when
 * the SSA form is complete and before the control flow is analyzed.
 */
void inlineCalls()
{
    if (kernNoInline) return;
    uint budget = inlineBudget;
    const nb0 = B.n;
    foreach (bi0; 0 .. nb0)
    {
        uint bi = bi0;
        for (uint v = B[bi].first; v < B[bi].last; v++)
        {
            if (ins[v].op != Op.call || blockOf[v] != bi) continue;
            auto ci = &calls[ins[v].c];
            if (!ci.sym || ci.variadic) continue;
            auto sf = cast(Symbol*)ci.sym;
            if (!tyfunc(sf.ty()) || !sf.Sfunc) continue;
            if ((sf.Sfunc.Fflags & (Finlinenest | Finlinecallee)) != Finlinecallee)   // as the tree inliner: only those marked for this function
            {
                if (inlLog) printf("INL %s: %s not offered\n", funcsym_p.Sident.ptr, sf.Sident.ptr);
                continue;
            }
            auto sb = cast(SavedBody*)sf.Sfunc.Fkernbody;
            if (!sb || sb.cost > budget)
            {
                if (inlLog) printf("INL %s: %s %s\n", funcsym_p.Sident.ptr, sf.Sident.ptr, sb ? "over budget".ptr : "no body".ptr);
                continue;
            }
            if (sb.objGen && sb.objGen != kernObjGen)
            {
                if (inlLog) printf("INL %s: %s has statics of another object file\n", funcsym_p.Sident.ptr, sf.Sident.ptr);
                continue;
            }
            {
                import core.stdc.stdlib : getenv, atol;
                __gshared long inlMax = -2;
                if (inlMax == -2) { auto e = getenv("DMD_KERN_INLMAX"); inlMax = e ? atol(e) : -1; }
                if (inlMax >= 0 && cast(long)statInlined >= inlMax) continue;     // (for bisecting)
            }
            const t = expand(v, bi, sb);
            if (t == none)
            {
                if (inlLog) printf("INL %s: %s does not fit\n", funcsym_p.Sident.ptr, sf.Sident.ptr);
                statRejected++; continue;
            }
            statInlined++;
            if (inlLog) printf("INL %s: expanded %s (%d)\n", funcsym_p.Sident.ptr, sf.Sident.ptr, cast(int)statInlined);
            if (!sb.used) { sb.used = true; statUsed++; if (sb.ahead) statAheadUsed++; }
            budget -= sb.cost;
            bi = t;
            v = B[bi].first - 1;
        }
    }
    if (budget != inlineBudget)
    {
        /* The stores that came with the bodies get the memory epoch of their block after
         * them, as far as it is known: a number that is too low only keeps a later load
         * from taking the value
         */
        foreach (b; 0 .. B.n)
        {
            uint e = 0;
            foreach (k; B[b].first .. B[b].last)
            {
                if (blockOf[k] != b) continue;
                if (ins[k].op == Op.load) e = ins[k].b;
                else if (ins[k].op == Op.store)
                {
                    if (k < storeEpoch.n && storeEpoch[k] != none) e = storeEpoch[k];
                    else
                    {
                        if (storeEpoch.n <= k) { const n0 = storeEpoch.n; storeEpoch.setLen(k + 1); foreach (q; n0 .. k) storeEpoch[q] = none; }
                        storeEpoch[k] = ++e;
                    }
                }
            }
        }
        hasCalls = false;
        foreach (k; 0 .. ins.n)
            if (ins[k].op == Op.call || ins[k].op == Op.tlsaddr) { hasCalls = true; break; }
    }
}

/// Expand call v of block bi. Returns: the block with what followed the call, none if the body does not fit the call
private uint expand(uint v, uint bi, SavedBody* sb)
{
    const cidx = ins[v].c;
    const callTy = ins[v].ty;
    const inTry = B[bi].term == Term.inv && calls[cidx].inTry;
    if (calls[cidx].inTry && (!inTry || sb.hasCalls)) return none;
    // the second result of the call
    uint hi = none;
    foreach (k; v + 1 .. B[bi].last)
        if (ins[k].op == Op.callhi && ins[k].a == v) { hi = k; break; }
    // the parameters
    vmap.setLen(sb.nins);
    foreach (k; 0 .. sb.nins)
    {
        vmap[k] = none;
        auto i = &sb.ins[k];
        if (i.op != Op.param) continue;
        uint a = none;
        for (uint n = 0; n < ins[v].b; n += 2)
            if (args[ins[v].a + n + 1] == i.c) { a = resolve(args[ins[v].a + n]); break; }
        /* a narrower integer argument in a 64 bit register: the callee was compiled for the
         * upper bits being anything, as the calling conventions have it (a parameter of a
         * narrow type read as i64 is one stored whole to its frame slot)
         */
        if (a != none && i.ty == Ty.i64 && ins[a].ty < Ty.i64 && !isFloatVal(a)) { vmap[k] = a; continue; }
        if (a == none || !fits(a, i.ty))
        {
            if (inlLog) printf("INL   param %u: %s (arg %s t%d op %d, param t%d)\n", k, a == none ? "no argument".ptr : "does not fit".ptr, "".ptr, a == none ? -1 : ins[a].ty, a == none ? -1 : ins[a].op, i.ty);
            return none;
        }
        vmap[k] = a;
    }
    // the results
    uint nret = 0;
    foreach (k; 0 .. sb.nblk)
    {
        auto s = &sb.blks[k];
        if (s.term != Term.ret && s.term != Term.retv) continue;
        nret++;
        if (s.retHfaN || calls[cidx].hfaN)
        {   // floating point values in registers, which the call stores to its temporary
            if (s.term != Term.retv || s.retHfaN != calls[cidx].hfaN || s.retHfaEsz != calls[cidx].hfaEsz || hi != none) return none;
            continue;
        }
        if (callTy != Ty.none)
        {
            if (s.term != Term.retv || calls[cidx].reg1 != sb.retReg1) return none;
            const r = &sb.ins[s.cond];
            if (isFloat(callTy) ? r.ty != callTy || r.op == Op.fcmp
                                : !(r.op == Op.cmp || r.op == Op.fcmp || (!isFloat(r.ty) && tyBytes(r.ty) >= tyBytes(callTy))))
                return none;
        }
        if (hi != none)
        {
            if (s.retHi == none || calls[cidx].reg2 != sb.retReg2) return none;
            const r = &sb.ins[s.retHi];
            const hty = ins[hi].ty;
            if (isFloat(hty) ? r.ty != hty || r.op == Op.fcmp
                             : !(r.op == Op.cmp || r.op == Op.fcmp || (!isFloat(r.ty) && tyBytes(r.ty) >= tyBytes(hty))))
                return none;
        }
    }

    /* the arguments on the stack: the stores and copies to the outgoing argument area between the
     * call and the call before it write the parameters on the stack of the body, which become its locals
     */
    stackArgs.n = 0;
    {
        bool anyStack = false;
        foreach (k; 0 .. sb.nobjs) if (sb.objs[k].inOff >= 0) anyStack = true;
        if (anyStack)
        {
            foreach_reverse (k; B[bi].first .. v)
            {
                if (blockOf[k] != bi) continue;
                const op = ins[k].op;
                if (op == Op.call || op == Op.tlsaddr) break;
                if (op != Op.store && op != Op.memcpy) continue;
                const base = resolve(ins[k].a);
                if (ins[base].op != Op.frameaddr || ins[base].c != outObj) continue;
                const off = cast(int)ins[base].a + (op == Op.store ? cast(int)ins[k].c : 0);
                const size = op == Op.store ? tyBytes(ins[k].ty) : ins[k].c;
                uint o = none;
                foreach (q; 0 .. sb.nobjs)
                    if (sb.objs[q].inOff >= 0 && off >= sb.objs[q].inOff && off < sb.objs[q].inOff + cast(int)sb.objs[q].size) { o = q; break; }
                if (o == none) continue;        // an argument the body does not read
                if (off + cast(int)size > sb.objs[o].inOff + cast(int)sb.objs[o].size) return none;
                stackArgs.push(k); stackArgs.push(o); stackArgs.push(off - sb.objs[o].inOff);
            }
            foreach (q; 0 .. sb.nobjs)
            {
                if (sb.objs[q].inOff < 0) continue;
                bool found = false;
                for (uint n = 0; n < stackArgs.n; n += 3) if (stackArgs[n + 1] == q && stackArgs[n + 2] == 0) found = true;
                if (!found) return none;
            }
        }
    }

    // split the block: what follows the call goes to block t
    const saveCur = cur;
    const saveLine = curLine;
    if (dbgLines) curLine = lineOf[v];
    const t = newBlock();
    const epochAt = calls[cidx].epoch;
    const bump = inTry ? 0 : 1;
    {
        auto b = &B[bi];
        auto tb = &B[t];
        tb.sealed = true;
        tb.first = v + 1; tb.last = b.last; b.last = v + 1;
        tb.term = b.term; tb.cond = b.cond; tb.s0 = b.s0; tb.s1 = b.s1; tb.retHi = b.retHi;
        tb.retHfaN = b.retHfaN; tb.retHfaEsz = b.retHfaEsz;
        tb.memEpoch = b.memEpoch >= epochAt + bump ? b.memEpoch - epochAt - bump : 0;
        b.memEpoch = epochAt;
        foreach (k; tb.first .. tb.last)
        {
            if (blockOf[k] != bi || ins[k].op == Op.phi) continue;
            blockOf[k] = t;
            if (ins[k].op == Op.load) ins[k].b = ins[k].b >= epochAt + bump ? ins[k].b - epochAt - bump : 0;
            else if (ins[k].op == Op.call)
            {   // a later call of the block, which may be expanded next: its epoch is in t now
                auto ce = &calls[ins[k].c].epoch;
                *ce = *ce >= epochAt + bump ? *ce - epochAt - bump : 0;
            }
            else if (ins[k].op == Op.store && k < storeEpoch.n && storeEpoch[k] != none)
                storeEpoch[k] = storeEpoch[k] >= epochAt + bump ? storeEpoch[k] - epochAt - bump : none;
        }
        foreach (k; 0 .. nsuccs(*tb))
            for (uint e = B[succ(*tb, k)].predHead; e != none; e = edges[e].next)
                if (edges[e].from == bi) edges[e].from = t;
    }

    // the frame objects of the body
    omap.setLen(sb.nobjs);
    foreach (k; 0 .. sb.nobjs) { omap[k] = newTemp(sb.objs[k].size, sb.objs[k].alignment); frameObjs[omap[k]].pinned = sb.objs[k].pinned; }
    if (sb.maxOutArgs > maxOutArgs) maxOutArgs = sb.maxOutArgs;
    for (uint n = 0; n < stackArgs.n; n += 3)
    {
        auto i = &ins[stackArgs[n]];
        const fa = pure_(Op.frameaddr, Ty.i64, i.op == Op.store ? 0 : stackArgs[n + 2], 0, omap[stackArgs[n + 1]]);
        i = &ins[stackArgs[n]];
        i.a = fa;
        if (i.op == Op.store) i.c = stackArgs[n + 2];
    }

    // its blocks
    bmap.setLen(sb.nblk);
    foreach (k; 0 .. sb.nblk) { bmap[k] = newBlock(); B[bmap[k]].sealed = true; }
    cur = bi;
    // constants and addresses, which are the same value wherever they are made
    foreach (k; 0 .. sb.nins)
    {
        auto i = &sb.ins[k];
        if (i.op == Op.konst) vmap[k] = konst(i.ty, i.a | (cast(ulong)i.b << 32));
        else if (i.op == Op.frameaddr) vmap[k] = pure_(Op.frameaddr, Ty.i64, i.a, 0, i.c == outObj ? outObj : omap[i.c]);
        else if (i.op == Op.globaddr) vmap[k] = pure_(Op.globaddr, i.ty, i.a, i.b, i.c);
    }
    // the instructions: first with the operands as they are in the body
    foreach (k; 0 .. sb.nblk)
    {
        auto s = &sb.blks[k];
        const nbk = bmap[k];
        startBlock(nbk);
        B[nbk].memEpoch = s.memEpoch;
        uint lastPhi = none;
        foreach (j; s.first .. s.first + s.n)
        {
            Ins i = sb.ins[j];
            if (vmap[j] != none) continue;      // parameters
            const w = emitRaw(i.op, i.ty, i.a, i.b, i.c, i.fl);
            vmap[j] = w;
            if (i.op == Op.phi)
            {
                phiNext.setLen(ins.n);
                phiNext[w] = none;
                if (lastPhi == none) B[nbk].phiHead = w; else phiNext[lastPhi] = w;
                lastPhi = w;
            }
        }
        endBlock();
    }
    // then the operands
    foreach (k; 0 .. sb.nblk)
    {
        auto s = &sb.blks[k];
        foreach (j; s.first .. s.first + s.n)
        {
            auto si = &sb.ins[j];
            if (si.op == Op.param) continue;
            auto i = &ins[vmap[j]];
            switch (si.op)
            {
                case Op.phi:
                {
                    const first = phiops.n;
                    foreach (n; 0 .. si.b) phiops.push(vmap[sb.phiops[si.a + n]]);
                    i = &ins[vmap[j]];
                    i.a = first;
                    break;
                }
                case Op.call:
                {
                    const first = args.n;
                    for (uint n = 0; n < si.b; n += 2)
                    {
                        args.push(vmap[sb.args[si.a + n]]);
                        args.push(sb.args[si.a + n + 1]);
                    }
                    CallInfo c = sb.calls[si.c];
                    if (!c.sym) c.target = vmap[c.target];
                    if (c.hfaN) c.hfaObj = omap[c.hfaObj];
                    c.inTry = false;
                    const ci = calls.push(c);
                    i = &ins[vmap[j]];
                    i.a = first; i.c = ci;
                    break;
                }
                case Op.sel:
                    i.a = vmap[si.a]; i.b = vmap[si.b]; i.c = vmap[si.c];
                    break;
                default:
                    if (aIsValue(si.op))
                    {
                        i.a = vmap[si.a];
                        if (hasB(si.op)) i.b = vmap[si.b];
                    }
                    break;
            }
        }
    }
    // control flow
    tmp.n = 0;          // the blocks that return
    foreach (k; 0 .. sb.nblk)
    {
        auto s = &sb.blks[k];
        auto nb = &B[bmap[k]];
        nb.term = s.term;
        final switch (s.term)
        {
            case Term.jmp: nb.s0 = bmap[s.s0]; break;
            case Term.br: nb.cond = vmap[s.cond]; nb.s0 = bmap[s.s0]; nb.s1 = bmap[s.s1]; break;
            case Term.ret: case Term.retv:
                nb.term = Term.jmp; nb.s0 = t;
                tmp.push(k);
                break;
            case Term.sw:
                nb.cond = vmap[s.cond];
                nb.s0 = swsucc.n; nb.s1 = s.s1;
                foreach (n; 0 .. s.s1) { swsucc.push(bmap[sb.swsucc[s.s0 + n]]); swval.push(sb.swval[s.s0 + n]); }
                nb = &B[bmap[k]];
                break;
            case Term.exit: break;
            case Term.none: case Term.inv: assert(0);
        }
        // the predecessors, so that they are listed in the order of the body
        foreach_reverse (n; 0 .. s.npred) addEdge(bmap[sb.preds[s.pred + n]], bmap[k]);
    }
    B[bi].term = Term.jmp; B[bi].s0 = bmap[0];
    addEdge(bi, bmap[0]);
    if (calls[cidx].hfaN)
    {   // each return stores the values where the call would have
        const hn = calls[cidx].hfaN, he = calls[cidx].hfaEsz, hobj = calls[cidx].hfaObj;
        const ubyte hty = he == 4 ? Ty.f32 : Ty.f64;
        foreach (n; 0 .. tmp.n)
        {
            const rb = newBlock();
            B[rb].sealed = true;
            B[bmap[tmp[n]]].s0 = rb;
            addEdge(bmap[tmp[n]], rb);
            startBlock(rb);
            const src = splitAddr(vmap[sb.blks[tmp[n]].cond]);
            const dst = pure_(Op.frameaddr, Ty.i64, 0, 0, hobj);
            uint[4] vals;
            foreach (q; 0 .. hn) vals[q] = load(hty, Addr(src.base, src.off + cast(int)(q * he)));
            foreach (q; 0 .. hn) store(hty, Addr(dst, cast(int)(q * he)), vals[q]);
            endBlock();
            B[rb].term = Term.jmp; B[rb].s0 = t;
            addEdge(rb, t);
        }
    }
    else
        foreach (n; 0 .. tmp.n) addEdge(bmap[tmp[n]], t);

    // the value of the call
    uint result(bool second)
    {
        if (tmp.n == 1)
        {
            auto s = &sb.blks[tmp[0]];
            return vmap[second ? s.retHi : s.cond];
        }
        // the predecessors of t are listed last first
        const first = phiops.n;
        foreach_reverse (n; 0 .. tmp.n)
        {
            auto s = &sb.blks[tmp[n]];
            phiops.push(vmap[second ? s.retHi : s.cond]);
        }
        cur = t;
        const p = emitRaw(Op.phi, second ? ins[hi].ty : callTy, first, tmp.n, 0);
        phiNext.setLen(ins.n);
        phiNext[p] = B[t].phiHead; B[t].phiHead = p;
        return p;
    }
    if (callTy != Ty.none) { const r = result(false); ins[v].op = Op.copy; ins[v].a = r; }
    else ins[v].op = Op.nop;
    ins[v].fl = 0;
    if (hi != none) { const r = result(true); ins[hi].op = Op.copy; ins[hi].a = r; ins[hi].fl = 0; }

    if (inTry)
    {   // nothing unwinds from here any more
        auto tb = &B[t];
        const s0 = tb.s0, n = tb.s1;
        foreach (k; 1 .. n) removeEdge(t, swsucc[s0 + k]);
        tb = &B[t];
        tb.term = Term.jmp; tb.s0 = swsucc[s0];
    }
    if (sb.hasCalls) hasCalls = true;
    cur = saveCur;
    curLine = saveLine;
    return t;
}
