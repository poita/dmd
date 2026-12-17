/**
 * Direct lowering of function bodies from the typed syntax tree to the SSA of the
 * backend kernel (dmd.backend.kern), without the elem trees and blocks of e2ir and s2ir.
 *
 * It takes a function only if every statement and expression in it is one it handles;
 * otherwise, or if the kernel gives up on the way, the function goes the usual way.
 * DMD_KERN_DIRECT=0 turns it off; DMD_KERN_DIRECTWHY=1 prints why a function is left.
 * DMD_KERN_DIRECTNOROT=1 lowers loops with the test at the top (the kernel rotates them).
 *
 * Copyright:   Copyright (C) 2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 */
module dmd.glue.kdirect;

import core.stdc.stdio;
import core.stdc.stdlib : getenv, atoi, realloc, free;
import core.stdc.string : strcmp;

import dmd.aggregate;
import dmd.astenums;
import dmd.declaration;
import dmd.dstruct;
import dmd.dsymbol;
import dmd.expression;
import dmd.func;
import dmd.id;
import dmd.init;
import dmd.mtype;
import dmd.statement;
import dmd.tokens;
import dmd.typesem : size, toBasetype, nextOf, isZeroInit, equivalent, alignsize, isUnsigned, isIntegral;
import dmd.funcsem : needsClosure, isVirtual, hasNestedFrameRefs;
import dmd.expressionsem : toInteger;
import dmd.dsymbolsem : toAlias, isPOD;
import dmd.glue : totym;
import dmd.glue.toir : IRState, intrinsic_op, retStyle;
import dmd.glue.tocsym : toSymbol, toSrcpos;
import dmd.glue.toctype : Type_toCtype;
import dmd.location : Loc;
import dmd.target : target, Target;

import dmd.backend.cc;
import dmd.backend.cdef;
import dmd.backend.symbol : Symbol, symbol_add;
import dmd.backend.ty;
import dmd.backend.rtlsym : getRtlsym, RTLSYM;
import dmd.backend.type : type, type_alignsize;
import dmd.backend.kern.ssa;
import dmd.backend.kern.lower : kernEnabled, kernDirectBegin, kernAccess, kernAddressTaken, kernCopied,
    kernDirectStart, kernDirectEnd, kernDirectFailed, bail, bailed, bailWhy, V, K, TI, tinfo, val,
    frameAddr, symAddr, globalAddress, localIndex, frameObjs, fields, aggToMemory, aggStore, aggToVar, fieldVar,
    fieldRange, fieldsToMemory, toBool, arith, condOf, retValue, jumpTo, branchTo, widen, newTemp,
    callCore, CallDesc, CallArg, paramTmp, a64, ityOfSize;
import dmd.backend.oper;

package(dmd.glue):

/**
 * Lower the body of fd, whose symbol is sfunc and whose parameters are in its Flocsym,
 * to kernel SSA. Returns: true if done, and writefunc() is to follow with an empty body;
 * false if the function goes through Statement_toIR() as usual.
 */
bool kernDirect(FuncDeclaration fd, Symbol* sfunc, ref IRState irs)
{
    if (!directOn())
        return false;
    if (!kernEnabled(true))
        return false;
    const(char)* why = functionOk(fd, irs);
    {   // bisecting: DMD_KERN_DIRECTMAX=n lowers only the first n functions it can directly
        __gshared long directMax = -2; __gshared long directSeen;
        if (directMax == -2) { auto m = getenv("DMD_KERN_DIRECTMAX"); directMax = m ? atoi(m) : -1; }
        if (!why && directMax >= 0 && directSeen++ >= directMax) why = "DIRECTMAX";
        if (!why && directMax >= 0 && directSeen == directMax) fprintf(stderr, "KDIRECT last %s\n", fd.toPrettyChars());
    }
    if (!why)
    {
        Direct d;
        d.fd = fd; d.irs = &irs; d.sfunc = sfunc;
        d.refResult = fd.type.toBasetype().isTypeFunction().isRef;
        if (!d.check(fd.fbody))
            why = d.why;
        else
        {
            foreach (v; d.statics)
                writeStaticLocal(v);
            auto f = sfunc.Sfunc;
            const mark = f.Flocsym.length;
            foreach (vd; d.locals)
                symbol_add(toSymbol(vd));
            bool ok = kernDirectBegin(sfunc);
            if (ok)
            {
                if (fd.vthis)   // (the context of a nested function is read by ethis())
                    kernAccess(toSymbol(fd.vthis), 0, TYnptr, null, false);
                d.scanS(fd.fbody);
                ok = !bailed && kernDirectStart(sfunc);
            }
            if (ok)
            {
                d.lowerS(fd.fbody);
                if (!bailed)
                {   // falling off the end
                    endBlock();
                    B[cur].term = Term.ret;
                }
                ok = kernDirectEnd(sfunc);
            }
            if (ok)
            {
                statDone++;
                return true;
            }
            why = bailWhy;
            kernDirectFailed();
            f.Flocsym.setLength(mark);
            foreach (i, s; f.Flocsym[])
                s.Ssymnum = i;
        }
    }
    statLeft++;
    if (whyOn())
        fprintf(stderr, "KDIRECT %s: %s\n", fd.toPrettyChars(), why);
    return false;
}

/* The static locals the direct lowering wrote to the object file: the tree path, if it
 * then has the function, does not write them again
 */
private __gshared bool[void*] staticsWritten;

/* The functions written whose frames nested functions reach (hasNestedFrameRefs):
 * the Soffset of their locals is known
 */
private __gshared bool[void*] framesWritten;

/// fd has been written to the object file
void noteFrameWritten(FuncDeclaration fd)
{
    import dmd.funcsem : hasNestedFrameRefs;
    if (fd.hasNestedFrameRefs())
        framesWritten[cast(void*)fd] = true;
}

/* Whether the kernel takes thread locals: their addresses are calls in the trees
 * (__tls_get_addr with PIC on ELF, the descriptor's thunk on Mach-O), which it has
 */
bool tlsOk()
{
    return (config.objfmt == OBJ_MACH && target.isAArch64) || (config.objfmt == OBJ_ELF && (config.flags3 & CFG3pic) != 0);
}

/// A local declared static, extern, __gshared or thread local: data, not on the stack
bool isStaticLocal(VarDeclaration v)
{
    return v.isStatic() || (v.storage_class & (STC.extern_ | STC.tls | STC.gshared)) != 0;
}

bool staticLocalWritten(VarDeclaration v)
{
    return staticsWritten.length && (cast(void*)v in staticsWritten) !is null;
}

private void writeStaticLocal(VarDeclaration v)
{
    if (staticLocalWritten(v))
        return;
    staticsWritten[cast(void*)v] = true;
    import dmd.glue.toobj : toObjFile;
    toObjFile(v, false);
}

private:

__gshared int directSwitch = -1, whySwitch = -1;
__gshared bool kdNoRotate;     // DMD_KERN_DIRECTNOROT: leave loop rotation to the kernel pass
__gshared ulong statDone, statLeft;

bool directOn()
{
    if (directSwitch < 0)
    {
        auto p = getenv("DMD_KERN_DIRECT");
        directSwitch = p is null || p[0] != '0';
        kdNoRotate = getenv("DMD_KERN_DIRECTNOROT") !is null;
        if (directSwitch && getenv("DMD_KERN_PASSTIME"))
        {
            import core.stdc.stdlib : atexit;
            atexit(&directStats);
        }
    }
    return directSwitch != 0;
}

bool whyOn()
{
    if (whySwitch < 0)
        whySwitch = getenv("DMD_KERN_DIRECTWHY") !is null;
    return whySwitch != 0;
}

extern (C) void directStats()
{
    fprintf(stderr, "KDIRECT lowered %llu, left %llu\n", statDone, statLeft);
}

/// Why fd cannot be lowered directly, or null
const(char)* functionOk(FuncDeclaration fd, ref IRState irs)
{
    if (!fd.fbody) return "no body";
    if (irs.Cfile) return "C";
    // a nested function: its context is a hidden parameter, as `this` is (see Direct.ethis)
    if (fd.vthis && !fd.isThis() && !fd.isNested()) return "context";
    if (fd.hasDualContext) return "dual context";
    if (fd.needsClosure()) return "closure";
    // locals that nested functions reach through the frame: the elem path lays them out
    if (fd.closureVars.length || fd.hasNestedFrameRefs()) return "nested frame references";
    if (fd.ident == Id.require || fd.ident == Id.ensure) return "contract";
    if (fd.v_argptr) return "variadic";
    if (fd.hasInlineAsm) return "asm";
    if (fd.isCtorDeclaration() || fd.isDtorDeclaration() || fd.isStaticCtorDeclaration() || fd.isStaticDtorDeclaration() ||
        fd.isUnitTestDeclaration() || fd.isInvariantDeclaration() || fd.isNewDeclaration())
        return "special function";
    if (fd.interfaceVirtual) return "interface";
    if (fd.isSynchronized()) return "synchronized";
    if (fd.labtab) return "labels";
    if (fd.fdrequire || fd.fdensure || fd.frequires || fd.fensures) return "contracts";
    if (fd.isCMain() || fd.ident == Id.main) return "main";
    if (fd.isCrtCtor || fd.isCrtDtor) return "crt";
    if (irs.shidden) return "hidden result";
    if (irs.nullDerefCheck()) return "null checks";
    if (config.fulltypes && !(config.flags4 & CFG4optimized)) return "debug info";
    auto tf = fd.type.toBasetype().isTypeFunction();
    if (!tf) return "type";
    if (fd.vresult) return "result variable";
    if (!tf.isRef && !valueTypeOk(tf.next, true)) return "result type";
    if (fd.isThis() && !fd.vthis) return "member without this";
    if (fd.isThis() && fd.isThis().isInterfaceDeclaration()) return "interface member";
    if (fd.parameters)
        foreach (v; *fd.parameters)
        {
            if (v.storage_class & STC.lazy_) return "lazy parameter";
            if (!v.isReference() && !valueTypeOk(v.type, false)) { if (whyOn()) fprintf(stderr, "KPTYPE %s\n", v.type.toChars()); return "parameter type"; }
            if (v.inClosure || v.inAlignSection) return "parameter in closure";
        }
    return null;
}

/// v holds the address of its value: a ref variable, or a parameter the ABI passes as
/// the address of a copy (AArch64 aggregates over 16 bytes; Win64 odd sizes), whose
/// symbol has pointer type (see ISX64REF in e2ir)
bool refVar(VarDeclaration v)
{
    import dmd.glue.e2ir : ISX64REF;
    return v.isReference() || (v.isParameter() && ISX64REF(v));
}

/// A scalar the kernel holds in one register
bool scalarOk(Type t)
{
    t = t.toBasetype();
    switch (t.ty)
    {
        case Tbool, Tint8, Tuns8, Tint16, Tuns16, Tint32, Tuns32, Tint64, Tuns64,
             Tchar, Twchar, Tdchar, Tfloat32, Tfloat64, Tpointer, Tclass, Tnull:
            return true;
        default:
            return false;
    }
}

/// A plain struct: no copying, destruction or context
bool structOk(Type t)
{
    auto ts = t.toBasetype().isTypeStruct();
    if (!ts) return false;
    auto sd = ts.sym;
    // (a nested struct's context pointer is a field: copying it is a copy of its bytes)
    if (sd.sizeok != Sizeok.done || sd.postblit || sd.dtor || sd.hasCopyCtor || sd.hasMoveCtor ||
        sd.alignment.isPack() || sd.structsize == 0 || sd.structsize > 64)
        return false;
    // the fields: plain values, at their natural places
    foreach (v; sd.fields)
        if (!(scalarOk(v.type) || v.type.toBasetype().ty == Tarray || structOk(v.type)))
            return false;
    return true;
}

/// A struct that is not POD (a nested one): passed by the address of a copy
bool nonPod(Type t)
{
    auto ts = t.toBasetype().isTypeStruct();
    return ts && !ts.sym.isPOD();
}

bool valueTypeOk(Type t, bool voidOk)
{
    auto tb = t.toBasetype();
    if (tb.ty == Tvoid || tb.ty == Tnoreturn) return voidOk;
    return scalarOk(tb) || tb.ty == Tarray || structOk(tb);
}

bool isFloatType(Type t)
{
    const ty = t.toBasetype().ty;
    return ty == Tfloat32 || ty == Tfloat64;
}

/// Start loading p's cache line (the AST is cold by code generation time: many loads at once)
void prefetch(void* p)
{
    version (LDC)
    {
        import ldc.intrinsics : llvm_prefetch;
        if (p) llvm_prefetch(p, 0, 3, 1);
    }
    else version (GNU)
    {
        import gcc.builtins : __builtin_prefetch;
        if (p) __builtin_prefetch(p);
    }
}

/// The local variable or parameter of the function being lowered that e is, as a VarExp
VarDeclaration localVar(Expression e, FuncDeclaration fd)
{
    auto ve = e.isVarExp();
    if (!ve) return null;
    auto v = ve.var.isVarDeclaration();
    if (!v || v.ident == Id.ctfe || v.isDataseg() || (v.storage_class & (STC.manifest | STC.lazy_)) ||
        (v.parent !is fd && v.toParent2() !is fd))      // (the parent is usually fd itself)
        return null;
    return v;
}

/// A loop being lowered: where break and continue go
struct Loop { uint brk, cont; }

/// A place in memory or a local: si != none: the local of frame object si, at off
struct LV { uint si = none; uint off; Addr a; }

/* A stack whose storage is kept between functions (no GC append per function).
 * The first user at each nesting depth reuses that depth's buffer.
 */
struct Stack(T)
{
    private T* p;
    private size_t n, cap;
    private bool pooled;
    private __gshared T*[4] poolP;
    private __gshared size_t[4] poolCap;
    private __gshared uint poolDepth;

    @disable this(this);
    ~this()
    {
        if (pooled) { --poolDepth; poolP[poolDepth] = p; poolCap[poolDepth] = cap; }
        else if (p) free(p);
    }
    void opOpAssign(string op : "~")(T x)
    {
        if (n == cap)
        {
            if (!p && !cap && poolDepth < poolP.length)
            {
                pooled = true;
                p = poolP[poolDepth]; cap = poolCap[poolDepth]; poolP[poolDepth] = null;
                ++poolDepth;
            }
            if (n == cap)
            {
                cap = cap ? cap * 2 : 16;
                p = cast(T*) realloc(p, cap * T.sizeof);
                if (!p) assert(0);
            }
        }
        p[n++] = x;
    }
    void pop() { --n; }
    size_t length() const { return n; }
    size_t opDollar() const { return n; }
    ref T opIndex(size_t i) { return p[i]; }
    T[] opSlice() { return p[0 .. n]; }
}

struct Direct
{
    FuncDeclaration fd;
    IRState* irs;
    Symbol* sfunc;
    Stack!VarDeclaration locals;    // declared in the body, in order
    const(char)* why;
    Stack!Loop loops;
    Stack!uint defs;                // default blocks of the open switches
    bool refResult;                 // fd returns a reference: its return statements give lvalues
    Stack!VarDeclaration statics;   // the static locals declared in the body

    // ------------------------------------------------------------ what it handles

    bool no(const(char)* w) { if (!why) why = w; return false; }

    /// The initialization of ref local v (`ref x = lvalue`), if that is what it has
    static AssignExp refInit(VarDeclaration v)
    {
        auto ie = v._init ? v._init.isExpInitializer() : null;
        if (!ie || (ie.exp.op != EXP.construct && ie.exp.op != EXP.assign && ie.exp.op != EXP.blit)) return null;
        auto ae = cast(AssignExp)ie.exp;
        if (ae.memset != MemorySet.referenceInit) return null;
        auto ve = ae.e1.isVarExp();
        return ve && ve.var is v ? ae : null;
    }

    bool check(Statement s)
    {
        if (!s) return true;
        switch (s.stmt)
        {
            case STMT.Exp:
            {
                auto e = s.isExpStatement().exp;
                return !e || check(e, true);
            }
            case STMT.Compound: case STMT.CompoundDeclaration:
                foreach (s2; s.isCompoundStatement().statements[])
                    prefetch(cast(void*)s2);
                foreach (s2; s.isCompoundStatement().statements[])
                    if (!check(s2)) return false;
                return true;
            case STMT.Scope:
                return check(s.isScopeStatement().statement);
            case STMT.UnrolledLoop:
            {   // static foreach and foreach over a sequence: each copy of the body continues to the next
                brkOpen++; contOpen++;
                bool ok = true;
                foreach (s2; s.isUnrolledLoopStatement().statements[])
                    if (!check(s2)) { ok = false; break; }
                brkOpen--; contOpen--;
                return ok;
            }
            case STMT.If:
            {
                auto si = s.isIfStatement();
                if (si.param || si.match) return no("if parameter");
                return checkCond(si.condition) && check(si.ifbody) && check(si.elsebody);
            }
            case STMT.For:
            {
                auto sf = s.isForStatement();
                if (!check(sf._init) || sf.condition && !checkCond(sf.condition) ||
                    sf.increment && !check(sf.increment, true)) return false;
                brkOpen++; contOpen++;
                const ok = check(sf._body);
                brkOpen--; contOpen--;
                return ok;
            }
            case STMT.Do:
            {
                auto sd = s.isDoStatement();
                brkOpen++; contOpen++;
                const ok = check(sd._body);
                brkOpen--; contOpen--;
                return ok && checkCond(sd.condition);
            }
            case STMT.Switch:
            {
                auto ss = s.isSwitchStatement();
                if (ss.param) return no("switch parameter");
                if (ss.hasVars) return no("switch with variable cases");
                if (ss.tryBody || ss.tryFinally) return no("switch in try");
                auto t = ss.condition.type.toBasetype();
                if (!t.isIntegral() && t.ty != Tbool) return no("switch type");
                if (ss.cases) foreach (cs; *ss.cases) if (!cs.exp.isIntegerExp()) return no("case value");
                if (!check(ss.condition, false)) return false;
                brkOpen++; switchesOpen++;
                const ok = check(ss._body);
                brkOpen--; switchesOpen--;
                return ok;
            }
            case STMT.Case:
                return switchesOpen > 0 && check(s.isCaseStatement().statement) || no("case");
            case STMT.Default:
                return switchesOpen > 0 && check(s.isDefaultStatement().statement) || no("default");
            case STMT.Return:
            {
                auto sr = s.isReturnStatement();
                if (!sr.exp) return true;
                if (refResult) return checkLvalue(sr.exp, true);
                return check(sr.exp, sr.exp.type.toBasetype().ty == Tvoid);
            }
            case STMT.Break:
                if (s.isBreakStatement().ident) return no("labeled break");
                return brkOpen > 0 || no("break outside loop");
            case STMT.Continue:
                if (s.isContinueStatement().ident) return no("labeled continue");
                return contOpen > 0 || no("continue outside loop");
            case STMT.Import:
                return true;
            case STMT.Throw:
                return check(s.isThrowStatement().exp, false);
            default:
                { if (whyOn()) fprintf(stderr, "KSTMT %d\n", cast(int)s.stmt); return no("statement"); }
        }
    }
    uint brkOpen, contOpen, switchesOpen;   // (check: enclosing break and continue targets, switches)

    bool checkCond(Expression e)
    {
        auto t = e.type.toBasetype();
        if (!(scalarOk(t) || t.ty == Tarray)) return no("condition type");
        return check(e, false);
    }

    /** Is e an lvalue it handles?
     * Params:
     *  asBase = only its address is used (a field of it is read or written, or its
     *      address taken): a struct of any layout and size will do when it is in memory
     */
    bool checkLvalue(Expression e, bool asBase = false)
    {
        switch (e.op)
        {
            case EXP.variable:
            {
                auto v = e.isVarExp().var.isVarDeclaration();
                if (!v) return no("lvalue symbol");
                if (asBase && v.isDataseg() && (!v.isThreadlocal() || tlsOk()) && !(v.storage_class & STC.manifest) &&
                    v.type.toBasetype().ty == Tstruct)
                    return true;    // a global struct: at its address
                return checkVar(v);
            }
            case EXP.dotVariable:
            {
                auto dv = e.isDotVarExp();
                auto v = dv.var.isVarDeclaration();
                if (!v || !v.isField()) return no("dot lvalue");
                if (v.isBitFieldDeclaration()) return no("bit field");
                auto t1 = dv.e1.type.toBasetype();
                if (t1.ty == Tstruct) return checkLvalue(dv.e1, !structOk(t1)) || no("field of struct");
                if (t1.ty == Tclass) return check(dv.e1, false);
                return no("dot of type");
            }
            case EXP.this_:
                if (!ownThis(e)) return no("outer this");
                return fd.vthis && e.type.toBasetype().ty == Tstruct || no("this lvalue");
            case EXP.star:
                return check(e.isPtrExp().e1, false);
            case EXP.index:
            {
                auto ie = e.isIndexExp();
                if (ie.lengthVar) return no("$ in index");
                auto t1 = ie.e1.type.toBasetype();
                if (t1.ty != Tarray && t1.ty != Tpointer) return no("index of type");
                if (t1.ty == Tarray && irs.arrayBoundsCheck(ie) && !ie.indexIsInBounds) return no("bounds check");
                if (!valueTypeOk(ie.type, false) && !(asBase && ie.type.toBasetype().ty == Tstruct))
                    return no("element type");
                return check(ie.e1, false) && check(ie.e2, false);
            }
            case EXP.comma:
                return check(e.isCommaExp().e1, true) && checkLvalue(e.isCommaExp().e2, asBase);
            case EXP.call:
            {   // a call returning a reference
                auto ce = e.isCallExp();
                if (!ce.f || !isRefCall(ce)) return no("lvalue call");
                return checkCall(ce);
            }
            default:
                return no("lvalue");
        }
    }

    /// `this` of fd itself, not of an enclosing function (ThisExp.var: see visitThis in e2ir)
    bool ownThis(Expression e)
    {
        auto te = e.isThisExp();
        return !te || !te.var || te.var.toParent2() is fd;
    }

    /* ------------------------------------------------------------ contexts (as getEthis in toir)
     * The context of a nested function is its hidden parameter fd.vthis. getEthis() builds
     * an expression from it: here that is an EV, a value or a load not yet made (OPind),
     * since a variable's address is that expression with OPaddr in front.
     */
    static struct EV { uint p = none; bool ind; bool sthis; }

    /// The frames of these functions are laid out (their locals that nested functions reach have Soffset)
    static bool frameWritten(FuncDeclaration f) { return framesWritten.length && (cast(void*)f in framesWritten) !is null; }

    uint evValue(EV ev)
    {
        if (ev.sthis) return thisValue();
        if (ev.ind) return load(Ty.i64, Addr(ev.p, 0));
        return ev.p;
    }

    /// *(ev + off)
    EV evDeref(EV ev, uint off, bool emit)
    {
        EV r; r.ind = true;
        if (emit)
        {
            r.p = evValue(ev);
            if (off) r.p = joinAddr(Addr(r.p, off));
        }
        return r;
    }

    /** The walk of getEthis(target, fdp, origSc): emit = false only checks that it can be
     * made (no frame address of fd, no dual contexts)
     */
    bool ethis(Dsymbol target, Dsymbol fdp, Dsymbol origSc, bool emit, ref EV ev)
    {
        import dmd.dsymbolsem : toParentP, followInstantiationContext;
        Dsymbol ctxt0 = fdp ? fdp : target;
        Dsymbol ctxt1 = origSc ? origSc.toParent2() : null;
        if (!fdp) fdp = target.toParent2();
        Dsymbol fdparent = fdp;
        if (target.ident == Id.require || target.ident == Id.ensure) return no("contract context");
        if (fdparent is fd)
        {   // a function nested in fd: fd has no frame references (functionOk)
            if (fd.vthis) ev.sthis = true;
            else if (emit) ev.p = konst(Ty.i64, 0);
            return true;
        }
        if (!fd.vthis) return no("no context");
        ev.sthis = true;
        Dsymbol s = fd;
        while (target !is s)
        {
            if (auto f = s.isFuncDeclaration())
            {
                if (f.hasDualContext) return no("dual context");
            }
            else
            {
                auto ad = s.isAggregateDeclaration();
                if (!ad || !ad.isNested() || !ad.vthis) return no("context of aggregate");
                if (ad.vthis2 || followInstantiationContext(ad, ctxt0, ctxt1)) return no("dual context");
                ev = evDeref(ev, ad.vthis.offset, emit);
            }
            auto up = s.toParentP(ctxt0, ctxt1);
            if (!up) return no("context");
            if (fdparent is up) break;
            auto fdp2 = up.isFuncDeclaration();
            if (fdp2 && fdp2.hasNestedFrameRefs()) ev = evDeref(ev, 0, emit);
            s = up;
        }
        return true;
    }

    /// v is a local of an enclosing function, reached through the context
    bool outerVarOk(VarDeclaration v, Dsymbol origSc = null)
    {
        auto fv = v.toParent2().isFuncDeclaration();
        if (!fv) return no("variable of another function");
        if (v.isReference() || refVar(v)) return no("outer reference");
        if (v.inAlignSection) return no("outer aligned variable");
        if (fv.isNRVO && fv.nrvo_var is v || fv.shidden && v.nrvo) return no("outer result variable");
        if (!valueTypeOk(v.type, false)) return no("outer variable type");
        if (fv.isVirtual() && (fv.fdrequire || fv.fdensure)) return no("outer variable of contracts");
        if (!v.inClosure && !frameWritten(fv)) return no("outer frame not laid out");
        EV ev;
        if (!ethis(fv, null, origSc, false, ev)) return false;
        return ev.ind || no("outer variable address");
    }

    /// The place of outer variable v (outerVarOk)
    LV outerVar(VarDeclaration v, Dsymbol origSc)
    {
        LV r;
        auto fv = v.toParent2().isFuncDeclaration();
        EV ev;
        if (!ethis(fv, null, origSc, true, ev) || !ev.ind) { bail("direct: outer variable"); r.a = Addr(konst(Ty.i64, 0), 0); return r; }
        int off;
        if (v.inClosure) off = v.offset;
        else
        {
            off = cast(int)symOf(v).Soffset;
            if (fv.vthis) off -= cast(int)symOf(fv.vthis).Soffset;
        }
        r.a = splitAddr(ev.p);
        r.a.off += off;
        return r;
    }

    bool checkVar(VarDeclaration v)
    {
        if (v.ident == Id.ctfe) return true;
        if (v.storage_class & STC.lazy_) return no("lazy");
        if (v.isDataseg())
        {
            if (v.isThreadlocal() && !tlsOk()) return no("thread local");
            if (v.storage_class & STC.manifest) return no("manifest");
            return valueTypeOk(v.type, false) || no("global type");
        }
        if (v.parent !is fd && v.toParent2() !is fd) return outerVarOk(v);
        if (v.inClosure || v.inAlignSection) return no("closure variable");
        if (v.isReference() && !v.isParameter() && !refInit(v)) return no("ref local");
        if (!v.isReference() && !valueTypeOk(v.type, false)) return no("variable type");
        return true;
    }

    /// Is e an expression it handles? (unused: only its effects are wanted)
    bool check(Expression e, bool unused)
    {
        if (!e) return no("null expression");
        if (auto be = e.isBinExp()) { prefetch(cast(void*)be.e1); prefetch(cast(void*)be.e2); }
        prefetch(cast(void*)e.type);
        auto tb = e.type ? e.type.toBasetype() : null;
        if (!tb) return no("no type");
        if (!(unused && tb.ty == Tvoid) && !valueTypeOk(tb, unused)) return no("expression type");
        switch (e.op)
        {
            case EXP.int64:
                return true;
            case EXP.float64:
                return isFloatType(tb) || no("real constant");
            case EXP.null_:
                return true;
            case EXP.variable:
            {
                auto v = e.isVarExp().var.isVarDeclaration();
                if (!v) return no("symbol");
                return checkVar(v);
            }
            case EXP.this_:
                if (!ownThis(e)) return no("outer this");
                return fd.vthis !is null || no("this");
            case EXP.dotVariable:
            case EXP.star:
            case EXP.index:
                return checkLvalue(e);
            case EXP.address:
            {
                auto ae = e.isAddrExp();
                if (ae.e1.op == EXP.variable && ae.e1.isVarExp().var.isFuncDeclaration()) return no("function address");
                return checkLvalue(ae.e1, true);
            }
            case EXP.slice:
            {
                auto se = e.isSliceExp();
                if (se.lengthVar) return no("$ in slice");
                auto t1 = se.e1.type.toBasetype();
                if (t1.ty != Tarray && !(t1.ty == Tpointer && se.lwr)) return no("slice of type");
                if (se.lwr && irs.arrayBoundsCheck(se) &&
                    !((se.upperIsInBounds || t1.ty == Tpointer) && se.lowerIsLessThanUpper)) return no("slice bounds check");
                return check(se.e1, false) && (!se.lwr || check(se.lwr, false) && check(se.upr, false));
            }
            case EXP.arrayLength:
            {
                auto e1 = e.isArrayLengthExp().e1;
                return e1.type.toBasetype().ty == Tarray && check(e1, false) || no("length");
            }
            case EXP.declaration:
            {
                auto de = e.isDeclarationExp();
                auto v = de.declaration.isVarDeclaration();
                if (!v)
                {
                    if (de.declaration.isAliasDeclaration()) return true;
                    return no("declaration");
                }
                if (v.storage_class & STC.manifest)
                    return true;        // a constant: no code
                if (isStaticLocal(v))
                {   // written to the object file as Dsymbol_toElem() does, before the body is lowered
                    if (v.toAlias() !is v) return no("alias local");
                    statics ~= v;
                    return true;
                }
                if (v.isDataseg())
                    return no("static local");
                if (v.isReference())
                {   // a pointer in a local, set once by its initializer
                    if (v.toParent2() !is fd || v.toAlias() !is v) return no("ref local");
                    auto ae = refInit(v);
                    if (!ae) return no("ref local initializer");
                    locals ~= v;
                    return checkLvalue(ae.e2, true);
                }
                if (v.needsScopeDtor() || v.edtor) return no("destructor");
                if (!valueTypeOk(v.type, false)) return no("local type");
                if (v.parent !is fd && v.toParent2() !is fd) return no("local of another function");
                if (v.toAlias() !is v) return no("alias local");
                locals ~= v;
                if (v._init)
                {
                    if (v._init.isVoidInitializer()) return true;
                    auto ie = v._init.isExpInitializer();
                    if (!ie) return no("initializer");
                    return check(ie.exp, true);
                }
                return true;
            }
            case EXP.assign: case EXP.construct: case EXP.blit:
            {
                auto ae = cast(AssignExp)e;
                auto t1 = ae.e1.type.toBasetype();
                if (ae.memset != MemorySet.none) return no("block assign");
                if (!valueTypeOk(t1, false)) return no("assign type");
                if (ae.e1.op == EXP.arrayLength || ae.e1.op == EXP.slice) return no("assign to length or slice");
                if (t1.ty == Tstruct && ae.e2.op == EXP.int64)
                {   // T x; of an all-zero struct: the initializer is the integer 0 (see dsymbolsem)
                    if (ae.e2.isIntegerExp().toInteger() != 0) return no("struct from integer");
                    return checkLvalue(ae.e1);
                }
                if (ae.e2.op == EXP.structLiteral)
                {
                    if (!checkLvalue(ae.e1)) return false;
                    return checkStructLit(ae.e2.isStructLiteralExp());
                }
                return checkLvalue(ae.e1) && check(ae.e2, false);
            }
            case EXP.addAssign: case EXP.minAssign: case EXP.mulAssign: case EXP.divAssign: case EXP.modAssign:
            case EXP.andAssign: case EXP.orAssign: case EXP.xorAssign:
            case EXP.leftShiftAssign: case EXP.rightShiftAssign: case EXP.unsignedRightShiftAssign:
            {
                auto be = e.isBinAssignExp();
                if (!scalarOk(be.e1.type)) return no("op-assign type");
                if (be.e1.op == EXP.cast_) return no("op-assign through cast");
                if (e.op == EXP.modAssign && isFloatType(be.e1.type)) return no("float remainder");
                if (be.e1.type.toBasetype().ty == Tbool) return no("op-assign bool");
                return checkLvalue(be.e1) && check(be.e2, false);
            }
            case EXP.plusPlus: case EXP.minusMinus:
            {
                auto pe = e.isPostExp();
                if (!scalarOk(pe.e1.type) || pe.e1.type.toBasetype().ty == Tbool) return no("increment type");
                return checkLvalue(pe.e1) && check(pe.e2, false);
            }
            case EXP.add: case EXP.min: case EXP.mul: case EXP.div: case EXP.mod:
            case EXP.and: case EXP.or: case EXP.xor:
            case EXP.leftShift: case EXP.rightShift: case EXP.unsignedRightShift:
            {
                auto be = e.isBinExp();
                if (!scalarOk(tb) || tb.ty == Tbool && e.op != EXP.and && e.op != EXP.or && e.op != EXP.xor) return no("arithmetic type");
                if (e.op == EXP.mod && isFloatType(tb)) return no("float remainder");
                if (!scalarOk(be.e1.type) || !scalarOk(be.e2.type)) return no("operand type");
                return check(be.e1, false) && check(be.e2, false);
            }
            case EXP.lessThan: case EXP.greaterThan: case EXP.lessOrEqual: case EXP.greaterOrEqual:
            case EXP.equal: case EXP.notEqual: case EXP.identity: case EXP.notIdentity:
            {
                auto be = e.isBinExp();
                auto t1 = be.e1.type.toBasetype(), t2 = be.e2.type.toBasetype();
                if (t1.ty == Tarray && t2.ty == Tarray && (e.op == EXP.identity || e.op == EXP.notIdentity))
                    return check(be.e1, false) && check(be.e2, false);
                if (!scalarOk(t1) || !scalarOk(t2)) return no("comparison type");
                if ((e.op == EXP.identity || e.op == EXP.notIdentity) && isFloatType(t1)) return no("float identity");
                if (t1.ty == Tclass && (e.op == EXP.equal || e.op == EXP.notEqual)) return no("class equality");
                return check(be.e1, false) && check(be.e2, false);
            }
            case EXP.andAnd: case EXP.orOr:
            {
                auto be = e.isBinExp();
                if (tb.ty != Tbool && tb.ty != Tvoid) return no("logical type");
                const t2 = be.e2.type.toBasetype().ty;
                return checkCond(be.e1) && (t2 == Tvoid ? check(be.e2, true) : checkCond(be.e2));
            }
            case EXP.not:
                return checkCond(e.isNotExp().e1);
            case EXP.negate: case EXP.tilde:
            {
                auto ue = e.isUnaExp();
                if (!scalarOk(tb) || tb.ty == Tbool || tb.ty == Tpointer || tb.ty == Tclass) return no("unary type");
                return check(ue.e1, false);
            }
            case EXP.cast_:
            {
                auto ce = e.isCastExp();
                auto from = ce.e1.type.toBasetype();
                if (tb.ty == Tvoid) return check(ce.e1, true);
                if (!castOk(from, tb))
                {
                    if (!why && getenv("DMD_KERN_DIRECTWHY") && getenv("DMD_KERN_DIRECTWHY")[0] == '2')
                        fprintf(stderr, "KDCAST %s -> %s\n", from.toChars(), tb.toChars());
                    return no("cast");
                }
                return check(ce.e1, false);
            }
            case EXP.comma:
            {
                auto ce = e.isCommaExp();
                return check(ce.e1, true) && check(ce.e2, unused);
            }
            case EXP.question:
            {
                auto ce = e.isCondExp();
                if (tb.ty != Tvoid && !scalarOk(tb) && tb.ty != Tarray) return no("?: type");
                return checkCond(ce.econd) && check(ce.e1, unused) && check(ce.e2, unused);
            }
            case EXP.call:
                return checkCall(e.isCallExp());
            case EXP.assert_:
            {   // nothing with -release; with -checkaction=halt: e1 || trap
                if (irs.params.useAssert != CHECKENABLE.on) return true;
                if (irs.params.checkAction != CHECKACTION.halt) return no("assert");
                return checkCond(e.isAssertExp().e1);
            }
            case EXP.string_:
            {
                if (tb.ty != Tarray && tb.ty != Tpointer) return no("string type");
                return true;
            }
            case EXP.structLiteral:
                return no("struct literal");
            case EXP.halt:
                return true;
            case EXP.typeid_:
            {
                import dmd.dtemplate : isType;
                auto t = isType(e.isTypeidExp().obj);
                if (target.os & Target.OS.Windows) return no("typeid on Windows");
                return t && t.ty != Terror || no("typeid of an expression");
            }
            default:
                if (!why) { __gshared char[48][256] names; __gshared bool[256] named; auto o = cast(ubyte)e.op;
                    import core.stdc.stdio : snprintf;
                    if (!named[o]) { named[o] = true; snprintf(names[o].ptr, 48, "expression #%d", o); }
                    why = names[o].ptr; if (getenv("DMD_KERN_DIRECTWHY") && getenv("DMD_KERN_DIRECTWHY")[0] == '2') fprintf(stderr, "KDEXP %s\n", e.toChars()); }
                return false;
        }
    }

    bool checkStructLit(StructLiteralExp sle)
    {
        if (!structOk(sle.type)) return no("struct literal type");
        if (sle.sd.isNested()) return no("nested struct literal");
        if (sle.useStaticInit || sle.origin !is sle) return no("struct literal init");
        auto sd = sle.sd;
        if (!sle.elements || sle.elements.length != sd.fields.length) return no("struct literal elements");
        foreach (i, el; *sle.elements)
        {
            auto v = sd.fields[i];
            if (!el)
            {
                if (v._init || !v.type.isZeroInit(Loc.initial)) return no("struct literal default");
                continue;
            }
            if (!scalarOk(v.type) && v.type.toBasetype().ty != Tarray) return no("struct literal field type");
            if (!check(el, false)) return false;
        }
        // overlapping fields (unions)
        foreach (i, v; sd.fields)
            if (i && v.offset < sd.fields[i - 1].offset + sd.fields[i - 1].type.size()) return no("union");
        return true;
    }

    bool castOk(Type from, Type to)
    {
        if (!scalarOk(from) && from.ty != Tarray) return false;
        if (!scalarOk(to) && to.ty != Tarray) return false;
        if (from.ty == Tarray && to.ty == Tpointer) return true;     // its .ptr
        if (from.ty == Tarray || to.ty == Tarray)
            return from.ty == Tarray && to.ty == Tarray && from.nextOf().size() == to.nextOf().size();
        if (from.ty == Tclass || to.ty == Tclass)
            return from.ty == Tclass && to.ty == Tclass && from.equivalent(to);
        if (from.ty == Tnull) return to.ty == Tpointer || to.ty == Tclass;
        return true;
    }

    bool checkCall(CallExp ce)
    {
        FuncDeclaration f = ce.f;
        if (!f) return no("call of a function value");
        auto tf = f.type.toBasetype().isTypeFunction();
        if (!tf) return no("call type");
        if (intrinsic_op(f) != -1) return no("intrinsic");
        if (f.ident == Id.__alloca) return no("alloca");
        if (f.vthis && !f.isThis() && !f.isNested()) return no("call of function with context");
        if (f.isNested())
        {   // its context is passed as `this` is
            if (f.hasDualContext) return no("call of dual context function");
            if (ce.e1.op != EXP.variable) return no("nested call target");
            EV ev;
            if (!ethis(f, f.toParentLocal(), null, false, ev)) return false;
        }
        if (tf.parameterList.varargs != VarArg.none) return no("variadic call");
        if (tf.linkage != LINK.d && tf.linkage != LINK.c) return no("call linkage");
        if (retStyle(tf, f.needThis()) == RET.stack) return no("result in memory");
        if (!tf.isRef && !valueTypeOk(tf.next, true)) return no("call result type");
        if (tybasic(totym(ce.type)) == TYnoreturn) return no("noreturn call");
        if (f.isCtorDeclaration()) return no("constructor call");
        Expression ethis = null;
        if (ce.e1.op == EXP.variable)
        {
            if (f.isThis()) return no("member call without this");
        }
        else if (ce.e1.op == EXP.dotVariable)
        {
            auto dv = ce.e1.isDotVarExp();
            auto ad = f.isThis();
            if (!ad) return no("call of a static member");
            if (isVirtualCall(ce) && (ad.isInterfaceDeclaration() || cast(int)f.vtblIndex < 0)) return no("interface call");
            ethis = dv.e1;
            auto t = ethis.type.toBasetype();
            if (t.ty == Tstruct) { if (!checkLvalue(ethis, true)) return false; }
            else if (t.ty == Tclass || t.ty == Tpointer) { if (!check(ethis, false)) return false; }
            else return no("this type");
        }
        else
            return no("call target");
        const n = ce.arguments ? ce.arguments.length : 0;
        if (n != tf.parameterList.length) return no("argument count");
        foreach (i; 0 .. n)
        {
            auto arg = (*ce.arguments)[i];
            auto p = tf.parameterList[i];
            if (p.storageClass & STC.lazy_) return no("lazy argument");
            if (p.isReference())
            {
                if (!checkLvalue(arg, true)) return false;
                continue;
            }
            if (!valueTypeOk(arg.type, false)) return no("argument type");
            if (arg.op == EXP.structLiteral) return no("struct literal argument");
            if (!check(arg, false)) return false;
        }
        return true;
    }

    // ------------------------------------------------------------ how locals are accessed (as classifySymbols())

    Symbol* symOf(VarDeclaration v) { return toSymbol(v); }

    void note(VarDeclaration v, uint off, Type t, bool write)
    {
        kernAccess(symOf(v), off, totym(t), typeOf(t), write);
    }

    /// e as an lvalue: a local and an offset in it, if it is one
    VarDeclaration localPlace(Expression e, out uint off)
    {
        for (;;)
        {
            if (auto v = localVar(e, fd))
            {
                if (refVar(v)) return null;
                return v;
            }
            if (e.op == EXP.dotVariable)
            {
                auto dv = e.isDotVarExp();
                if (dv.e1.type.toBasetype().ty != Tstruct) return null;
                off += dv.var.isVarDeclaration().offset;
                e = dv.e1;
                continue;
            }
            return null;
        }
    }

    void scanS(Statement s)
    {
        if (!s || bailed) return;
        switch (s.stmt)
        {
            case STMT.Exp: if (auto e = s.isExpStatement().exp) scanE(e); break;
            case STMT.Compound: case STMT.CompoundDeclaration:
                foreach (s2; s.isCompoundStatement().statements[]) scanS(s2);
                break;
            case STMT.Scope: scanS(s.isScopeStatement().statement); break;
            case STMT.Throw: scanE(s.isThrowStatement().exp); break;
            case STMT.UnrolledLoop:
                foreach (s2; s.isUnrolledLoopStatement().statements[]) scanS(s2);
                break;
            case STMT.If:
            {
                auto si = s.isIfStatement();
                scanE(si.condition); scanS(si.ifbody); scanS(si.elsebody);
                break;
            }
            case STMT.For:
            {
                auto sf = s.isForStatement();
                scanS(sf._init);
                if (sf.condition) scanE(sf.condition);
                if (sf.increment) scanE(sf.increment);
                scanS(sf._body);
                break;
            }
            case STMT.Do:
            {
                auto sd = s.isDoStatement();
                scanS(sd._body); scanE(sd.condition);
                break;
            }
            case STMT.Switch:
            {
                auto ss = s.isSwitchStatement();
                scanE(ss.condition); scanS(ss._body);
                break;
            }
            case STMT.Case: scanS(s.isCaseStatement().statement); break;
            case STMT.Default: scanS(s.isDefaultStatement().statement); break;
            case STMT.Return:
                if (auto e = s.isReturnStatement().exp)
                {
                    if (refResult) scanAddress(e);
                    else scanE(e);
                }
                break;
            case STMT.Break: case STMT.Continue: case STMT.Import:
                break;
            default:    // (every statement check() takes must be scanned: what it leaves out is not seen as address taken)
                assert(0, "kdirect: statement check() takes but scanS does not");
        }
    }

    /// An lvalue that is read and/or written
    void scanLvalue(Expression e, bool write, bool read)
    {
        uint off;
        if (auto v = localPlace(e, off))
        {
            if (read) note(v, off, e.type, false);
            if (write) note(v, off, e.type, true);
            return;
        }
        scanInside(e);
    }

    /// The parts of an lvalue that are values: its base pointer, index
    void scanInside(Expression e)
    {
        switch (e.op)
        {
            case EXP.variable:
                if (auto v = localVar(e, fd))      // a ref parameter: its pointer is read
                    kernAccess(symOf(v), 0, TYnptr, null, false);
                break;
            case EXP.dotVariable:
            {
                auto dv = e.isDotVarExp();
                if (dv.e1.type.toBasetype().ty == Tstruct) scanInside(dv.e1);
                else scanE(dv.e1);
                break;
            }
            case EXP.this_: case EXP.super_:
                if (fd.vthis) kernAccess(symOf(fd.vthis), 0, TYnptr, null, false);
                break;
            case EXP.star: scanE(e.isPtrExp().e1); break;
            case EXP.index: scanE(e.isIndexExp().e1); scanE(e.isIndexExp().e2); break;
            case EXP.comma: scanE(e.isCommaExp().e1); scanInside(e.isCommaExp().e2); break;
            default: scanE(e); break;
        }
    }

    /// The address of lvalue e is taken
    void scanAddress(Expression e)
    {
        uint off;
        if (auto v = localPlace(e, off))
        {
            kernAddressTaken(symOf(v));
            return;
        }
        scanInside(e);
    }

    void scanE(Expression e)
    {
        if (bailed) return;
        switch (e.op)
        {
            case EXP.variable:
            case EXP.dotVariable:
            case EXP.star:
            case EXP.index:
                scanLvalue(e, false, true);
                break;
            case EXP.this_:
                scanInside(e);
                break;
            case EXP.address:
                scanAddress(e.isAddrExp().e1);
                break;
            case EXP.arrayLength:
                scanE(e.isArrayLengthExp().e1);
                break;
            case EXP.slice:
            {
                auto se = e.isSliceExp();
                scanE(se.e1);
                if (se.lwr) { scanE(se.lwr); scanE(se.upr); }
                break;
            }
            case EXP.declaration:
            {
                auto v = e.isDeclarationExp().declaration.isVarDeclaration();
                if (v && v.isReference())
                {
                    if (auto ae = refInit(v))
                    {
                        scanAddress(ae.e2);
                        kernAccess(symOf(v), 0, TYnptr, null, true);
                        kernAccess(symOf(v), 0, TYnptr, null, false);
                    }
                    break;
                }
                if (v && v._init && !isStaticLocal(v) && !(v.storage_class & STC.manifest))
                    if (auto ie = v._init.isExpInitializer()) scanE(ie.exp);
                break;
            }
            case EXP.assign: case EXP.construct: case EXP.blit:
            {
                auto ae = cast(AssignExp)e;
                if (ae.e1.type.toBasetype().ty == Tstruct && ae.e2.op == EXP.int64)
                {
                    scanLvalue(ae.e1, true, false);
                    break;
                }
                if (auto sle = ae.e2.isStructLiteralExp())
                {
                    scanLvalue(ae.e1, true, false);
                    foreach (el; *sle.elements) if (el) scanE(el);
                    break;
                }
                scanE(ae.e2);
                scanLvalue(ae.e1, true, false);
                if (ae.e1.type.toBasetype().ty == Tstruct)
                {
                    uint o1, o2;
                    auto v1 = localPlace(ae.e1, o1), v2 = localPlace(ae.e2, o2);
                    if (v1 && v2 && o1 == 0 && o2 == 0) kernCopied(symOf(v1), symOf(v2));
                }
                break;
            }
            case EXP.addAssign: case EXP.minAssign: case EXP.mulAssign: case EXP.divAssign: case EXP.modAssign:
            case EXP.andAssign: case EXP.orAssign: case EXP.xorAssign:
            case EXP.leftShiftAssign: case EXP.rightShiftAssign: case EXP.unsignedRightShiftAssign:
            case EXP.plusPlus: case EXP.minusMinus:
            {
                auto be = e.isBinExp();
                scanE(be.e2);
                scanLvalue(be.e1, true, true);
                break;
            }
            case EXP.assert_:   // (as check(): nothing with -release)
                if (irs.params.useAssert == CHECKENABLE.on) scanE(e.isAssertExp().e1);
                break;
            case EXP.call:
            {
                auto ce = e.isCallExp();
                auto tf = ce.f.type.toBasetype().isTypeFunction();
                if (auto dv = ce.e1.isDotVarExp())
                {
                    if (dv.e1.type.toBasetype().ty == Tstruct) scanAddress(dv.e1);
                    else scanE(dv.e1);
                }
                if (ce.arguments)
                    foreach (i, arg; *ce.arguments)
                    {
                        if (tf.parameterList[i].isReference()) scanAddress(arg);
                        else scanE(arg);
                    }
                break;
            }
            default:
                if (auto ce = e.isCondExp()) { scanE(ce.econd); scanE(ce.e1); scanE(ce.e2); }   // (a BinExp too)
                else if (auto be = e.isBinExp()) { scanE(be.e1); scanE(be.e2); }
                else if (auto ue = e.isUnaExp()) scanE(ue.e1);
                break;
        }
    }

    // ------------------------------------------------------------ types

    static type* typeOf(Type t)
    {
        auto tb = t.toBasetype();
        return tb.ty == Tstruct || tb.ty == Tsarray ? Type_toCtype(t) : null;
    }

    static TI ti(Type t)
    {   // a direct-mapped cache: types repeat a lot, and totym + tinfo is a long way round
        __gshared Type[1024] cacheT;
        __gshared TI[1024] cacheI;
        const h = (cast(size_t) cast(void*) t >> 4) & 1023;
        if (cacheT[h] is t) return cacheI[h];
        const r = tinfo(totym(t), typeOf(t));
        cacheT[h] = t; cacheI[h] = r;
        return r;
    }

    static ubyte kty(Type t) { return ti(t).ty; }

    static bool uns(Type t)
    {
        auto tb = t.toBasetype();
        return tb.isUnsigned() || tb.ty == Tpointer || tb.ty == Tclass || tb.ty == Tbool;
    }

    // ------------------------------------------------------------ statements

    void deadBlock()
    {
        const b = newBlock();
        sealBlock(b);
        startBlock(b);
    }

    /// Source position of the code made next (-g)
    void line(Loc loc)
    {
        if (dbgLines && loc.linnum)
        {
            Srcpos sp = toSrcpos(loc);
            setLine(sp);
        }
    }

    /// A loop condition cheap enough to test twice: no calls, assignments or declarations
    static bool smallCond(Expression e)
    {
        int budget = 12;
        bool walk(Expression e)
        {
            if (!e || --budget < 0) return false;
            switch (e.op)
            {
                case EXP.int64: case EXP.float64: case EXP.null_: case EXP.variable: case EXP.this_:
                    return true;
                case EXP.arrayLength: case EXP.not: case EXP.negate: case EXP.tilde: case EXP.star:
                case EXP.cast_: case EXP.dotVariable:
                    return walk(e.isUnaExp().e1);
                case EXP.index:
                {
                    auto ie = e.isIndexExp();
                    return walk(ie.e1) && walk(ie.e2);
                }
                case EXP.lessThan: case EXP.greaterThan: case EXP.lessOrEqual: case EXP.greaterOrEqual:
                case EXP.equal: case EXP.notEqual: case EXP.identity: case EXP.notIdentity:
                case EXP.andAnd: case EXP.orOr:
                case EXP.add: case EXP.min: case EXP.mul: case EXP.and: case EXP.or: case EXP.xor:
                case EXP.leftShift: case EXP.rightShift: case EXP.unsignedRightShift:
                {
                    auto be = e.isBinExp();
                    return walk(be.e1) && walk(be.e2);
                }
                default:
                    return false;
            }
        }
        return walk(e);
    }

    void lowerS(Statement s)
    {
        if (!s || bailed) return;
        if (dbgLines && s.stmt != STMT.Compound && s.stmt != STMT.CompoundDeclaration && s.stmt != STMT.Scope)
            line(s.loc);
        switch (s.stmt)
        {
            case STMT.Exp:
                if (auto e = s.isExpStatement().exp) effect(e);
                break;
            case STMT.Compound: case STMT.CompoundDeclaration:
                foreach (s2; s.isCompoundStatement().statements[]) lowerS(s2);
                break;
            case STMT.Scope:
                lowerS(s.isScopeStatement().statement);
                break;
            case STMT.UnrolledLoop:
            {
                const x = newBlock();
                foreach (s2; s.isUnrolledLoopStatement().statements[])
                {
                    if (!s2) continue;
                    const c = newBlock();
                    loops ~= Loop(x, c);
                    lowerS(s2);
                    loops.pop();
                    jumpTo(c);
                    sealBlock(c); startBlock(c);
                }
                jumpTo(x);
                sealBlock(x); startBlock(x);
                break;
            }
            case STMT.If:
            {
                auto si = s.isIfStatement();
                const t = newBlock(), j = newBlock();
                const f = si.elsebody ? newBlock() : j;
                branch(si.condition, t, f);
                sealBlock(t); startBlock(t);
                if (!si.isIfCtfeBlock()) lowerS(si.ifbody);
                jumpTo(j);
                if (si.elsebody)
                {
                    sealBlock(f); startBlock(f);
                    lowerS(si.elsebody);
                    jumpTo(j);
                }
                sealBlock(j); startBlock(j);
                break;
            }
            case STMT.For:
            {
                auto sf = s.isForStatement();
                lowerS(sf._init);
                if (sf.condition && !kdNoRotate && smallCond(sf.condition) && !constantBound(sf.condition))
                {   /* rotated here, as the kernel's rotateLoops would do (with a control flow analysis
                     * for each loop): the test before the loop and again at its bottom
                     *      if (c) { ph: do { body; c: increment; } while (c); }
                     */
                    const ph = newBlock(), bd = newBlock(), c = newBlock(), x = newBlock();
                    branch(sf.condition, ph, x);
                    sealBlock(ph); startBlock(ph);
                    jumpTo(bd);
                    startBlock(bd);
                    loops ~= Loop(x, c);
                    lowerS(sf._body);
                    loops.pop();
                    jumpTo(c);
                    sealBlock(c); startBlock(c);
                    if (sf.increment) effect(sf.increment);
                    branch(sf.condition, bd, x);
                    sealBlock(bd);
                    sealBlock(x); startBlock(x);
                    break;
                }
                const h = newBlock(), bd = newBlock(), c = newBlock(), x = newBlock();
                jumpTo(h);
                startBlock(h);
                if (sf.condition) branch(sf.condition, bd, x);
                else jumpTo(bd);
                sealBlock(bd); startBlock(bd);
                loops ~= Loop(x, c);
                lowerS(sf._body);
                loops.pop();
                jumpTo(c);
                sealBlock(c); startBlock(c);
                if (sf.increment) effect(sf.increment);
                jumpTo(h);
                sealBlock(h);
                sealBlock(x); startBlock(x);
                break;
            }
            case STMT.Do:
            {
                auto sd = s.isDoStatement();
                const bd = newBlock(), c = newBlock(), x = newBlock();
                jumpTo(bd);
                startBlock(bd);
                loops ~= Loop(x, c);
                lowerS(sd._body);
                loops.pop();
                jumpTo(c);
                sealBlock(c); startBlock(c);
                branch(sd.condition, bd, x);
                sealBlock(bd);
                sealBlock(x); startBlock(x);
                break;
            }
            case STMT.Switch:
            {
                auto ss = s.isSwitchStatement();
                const t = ti(ss.condition.type);
                uint v = val(value(ss.condition).lo);
                if (bailed) return;
                const bits = t.size * 8;
                if (bits < 64) v = ext(Op.zext, Ty.i64, v, bits);
                const x = newBlock();
                const def = ss.sdefault ? newBlock() : x;
                const ncase = ss.cases ? ss.cases.length : 0;
                endBlock();
                B[cur].term = Term.sw; B[cur].cond = v; B[cur].s0 = swsucc.n; B[cur].s1 = cast(uint)(ncase + 1);
                swsucc.push(def); swval.push(0); addEdge(cur, def);
                if (ncase) foreach (cs; *ss.cases)
                {
                    const cb = newBlock();
                    cs.extra = cast(void*)(cb + 1);
                    long cv = cs.exp.toInteger();
                    if (bits < 64) cv &= (1L << bits) - 1;
                    swsucc.push(cb); swval.push(cv); addEdge(cur, cb);
                }
                deadBlock();
                loops ~= Loop(x, loops.length ? loops[$ - 1].cont : none);
                defs ~= def;
                lowerS(ss._body);
                defs.pop();
                loops.pop();
                jumpTo(x);
                sealBlock(x); startBlock(x);
                break;
            }
            case STMT.Case:
            {
                auto cs = s.isCaseStatement();
                const cb = cast(uint)(cast(size_t)cs.extra - 1);
                jumpTo(cb);
                sealBlock(cb); startBlock(cb);
                lowerS(cs.statement);
                break;
            }
            case STMT.Default:
            {
                auto ds = s.isDefaultStatement();
                const cb = defs[$ - 1];
                jumpTo(cb);
                sealBlock(cb); startBlock(cb);
                lowerS(ds.statement);
                break;
            }
            case STMT.Return:
            {
                auto e = s.isReturnStatement().exp;
                if (!e || e.type.toBasetype().ty == Tvoid)
                {
                    if (e) effect(e);
                    if (bailed) return;
                    endBlock(); B[cur].term = Term.ret;
                }
                else if (refResult)
                {   // the address of the lvalue
                    V v;
                    v.lo = address(e);
                    if (bailed) return;
                    retValue(sfunc, v, ti(Type.tvoidptr), TYnptr, typeOf(Type.tvoidptr), false, 0, 0, 0);
                }
                else
                {
                    V v = value(e);
                    if (bailed) return;
                    retValue(sfunc, v, ti(e.type), totym(e.type), typeOf(e.type), false, 0, 0, 0);
                }
                deadBlock();
                break;
            }
            case STMT.Break:
                jumpTo(loops[$ - 1].brk);
                deadBlock();
                break;
            case STMT.Continue:
                jumpTo(loops[$ - 1].cont);
                deadBlock();
                break;
            case STMT.Import:
                break;
            case STMT.Throw:
            {   // a call of the runtime's throw, which does not return (as s2ir)
                V x = value(s.isThrowStatement().exp);
                if (bailed) return;
                auto sf = getRtlsym(config.ehmethod == EHmethod.EH_DWARF ? RTLSYM.THROWDWARF : RTLSYM.THROWC);
                const pbase = paramTmp.n;
                CallArg a;
                a.pre.lo = val(x.lo); a.ety = TYnptr; a.psize = 8; a.alsize = 8;
                paramTmp.push(a);
                CallDesc cd;
                cd.sf = sf; cd.tyf = sf.Stype.Tty;
                cd.rty = TYvoid; cd.rti = ti(Type.tvoid);
                callCore(cd, pbase);
                if (bailed) return;
                endBlock();
                B[cur].term = Term.exit;
                deadBlock();
                break;
            }
            default:
                bail("direct: statement");
                break;
        }
    }

    // ------------------------------------------------------------ conditions

    /// Branch to t if e is true, else to f
    void branch(Expression e, uint t, uint f)
    {
        if (dbgLines) line(e.loc);
        switch (e.op)
        {
            case EXP.andAnd:
            {
                auto be = e.isBinExp();
                const mid = newBlock();
                branch(be.e1, mid, f);
                sealBlock(mid); startBlock(mid);
                branch(be.e2, t, f);
                return;
            }
            case EXP.orOr:
            {
                auto be = e.isBinExp();
                const mid = newBlock();
                branch(be.e1, t, mid);
                sealBlock(mid); startBlock(mid);
                branch(be.e2, t, f);
                return;
            }
            case EXP.not:
                branch(e.isNotExp().e1, f, t);
                return;
            case EXP.comma:
                effect(e.isCommaExp().e1);
                branch(e.isCommaExp().e2, t, f);
                return;
            default:
                break;
        }
        const c = condition(e);
        if (bailed) return;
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

    /// e as a truth value
    uint condition(Expression e)
    {
        if (isCompare(e)) return compare(e.isBinExp());
        auto tb = e.type.toBasetype();
        if (tb.ty == Tarray)
        {   // a slice is true if its pointer is not null
            V v = value(e);
            return cmpop(Cond.ne, Ty.i64, val(v.hi), konst(Ty.i64, 0));
        }
        return toBool(value(e), ti(e.type));
    }

    static bool isCompare(Expression e)
    {
        switch (e.op)
        {
            case EXP.lessThan: case EXP.greaterThan: case EXP.lessOrEqual: case EXP.greaterOrEqual:
            case EXP.equal: case EXP.notEqual: case EXP.identity: case EXP.notIdentity:
                return true;
            default:
                return false;
        }
    }

    uint compare(BinExp be)
    {
        auto t1 = be.e1.type;
        if (t1.toBasetype().ty == Tarray)
        {   // `is` / `!is` of slices: both the length and the pointer
            V x = value(be.e1), y = value(be.e2);
            if (bailed) return konst(Ty.i32, 0);
            const same = be.op == EXP.identity;
            const c = same ? Cond.eq : Cond.ne;
            const l = cmpop(c, Ty.i64, val(x.lo), val(y.lo)), h = cmpop(c, Ty.i64, val(x.hi), val(y.hi));
            return binop(same ? Op.and : Op.or, Ty.i32, l, h);
        }
        const a = val(value(be.e1).lo), b = val(value(be.e2).lo);
        if (bailed) return konst(Ty.i32, 0);
        uint op;
        switch (be.op)
        {
            case EXP.lessThan: op = OPlt; break;
            case EXP.greaterThan: op = OPgt; break;
            case EXP.lessOrEqual: op = OPle; break;
            case EXP.greaterOrEqual: op = OPge; break;
            case EXP.equal: case EXP.identity: op = OPeqeq; break;
            default: op = OPne; break;
        }
        const tia = ti(t1);
        if (tia.kind == K.flt)
            return pure_(Op.fcmp, tia.ty, a, b, condOf(op, false));
        // the operands have the same type, as the frontend made them
        return cmpop(condOf(op, uns(be.e1.type) || uns(be.e2.type)), tia.ty, a, b);
    }

    // ------------------------------------------------------------ lvalues

    /// e as a 64-bit index
    uint index64(Expression e)
    {
        uint i = val(value(e).lo);
        const ity = ti(e.type);
        if (ity.ty != Ty.i64) i = ext(uns(e.type) ? Op.zext : Op.sext, Ty.i64, i, ity.size * 8);
        return i;
    }

    LV lvalue(Expression e)
    {
        LV r;
        switch (e.op)
        {
            case EXP.variable:
            {
                auto v = e.isVarExp().var.isVarDeclaration();
                if (!v.isDataseg() && v.parent !is fd && v.toParent2() !is fd)
                    return outerVar(v, e.isVarExp().originalScope);
                Symbol* s = symOf(v);
                if (refVar(v))
                {   // the parameter is the address
                    const si = localIndex(s);
                    r.a = splitAddr(val(readLocal(si, 0, Ty.i64, 8)));
                    return r;
                }
                const si = localIndex(s);
                if (si != none) { r.si = si; return r; }
                r.a = Addr(globalAddress(s), 0);
                return r;
            }
            case EXP.dotVariable:
            {
                auto dv = e.isDotVarExp();
                const off = dv.var.isVarDeclaration().offset;
                if (dv.e1.type.toBasetype().ty == Tstruct)
                {
                    r = lvalue(dv.e1);
                    if (r.si != none) r.off += off;
                    else r.a.off += off;
                    return r;
                }
                r.a = Addr(val(value(dv.e1).lo), off);
                return r;
            }
            case EXP.this_:
                r.a = Addr(val(thisValue()), 0);
                return r;
            case EXP.star:
                r.a = splitAddr(val(value(e.isPtrExp().e1).lo));
                return r;
            case EXP.index:
            {
                auto ie = e.isIndexExp();
                auto t1 = ie.e1.type.toBasetype();
                V a = value(ie.e1);
                uint i = val(value(ie.e2).lo);
                const p = t1.ty == Tarray ? val(a.hi) : val(a.lo);
                const esz = ie.type.size();
                const ity = ti(ie.e2.type);
                if (ity.ty != Ty.i64) i = ext(uns(ie.e2.type) ? Op.zext : Op.sext, Ty.i64, i, ity.size * 8);
                if (isConst(i))
                {
                    const off = cast(long)(constVal(i) * esz);
                    if (off == cast(int)off) { r.a = Addr(p, cast(int)off); return r; }
                }
                r.a = Addr(binop(Op.add, Ty.i64, p, binop(Op.mul, Ty.i64, i, konst(Ty.i64, esz))), 0);
                return r;
            }
            case EXP.comma:
                effect(e.isCommaExp().e1);
                return lvalue(e.isCommaExp().e2);
            case EXP.call:      // returning a reference
                r.a = splitAddr(val(call(e.isCallExp()).lo));
                return r;
            default:
                bail("direct: lvalue");
                r.a = Addr(konst(Ty.i64, 0), 0);
                return r;
        }
    }

    uint thisValue()
    {
        const si = localIndex(symOf(fd.vthis));
        return readLocal(si, 0, Ty.i64, 8);
    }

    /// Read the scalar of type ty, size bytes, at offset off of local si
    uint readLocal(uint si, uint off, ubyte ty, uint size)
    {
        if (si == none) { bail("direct: not a local"); return konst(ty, 0); }
        auto fo = &frameObjs[si];
        switch (fo.state)
        {
            case 1:
            {
                uint x = readVar(fo.var, cur);
                if (size < fo.size && !isFloat(fo.ty) && !isFloat(ty))
                {   // a part of an integer
                    if (off) x = binop(Op.shr, fo.ty, x, konst(fo.ty, off * 8));
                    return x;
                }
                if (off || isFloat(fo.ty) != isFloat(ty) || size != fo.size) break;
                return x;
            }
            case 2:
                if ((off == 0 || off == 8) && size == 8 && !isFloat(ty)) return readVar(fo.var + off / 8, cur);
                break;
            case 3:
            {
                const var = fieldVar(si, off, ty);
                if (var != none) return readVar(var, cur);
                break;
            }
            default:
                return load(ty, Addr(frameAddr(si, 0), off));
        }
        bail("direct: local access");
        return konst(ty, 0);
    }

    /// Write the scalar x of type ty, size bytes, at offset off of local si
    void writeLocal(uint si, uint off, ubyte ty, uint size, uint x)
    {
        auto fo = &frameObjs[si];
        switch (fo.state)
        {
            case 1:
            {
                const vty = fo.ty;
                if (size < fo.size && !isFloat(vty) && !isFloat(ty))
                {   // a part of an integer: shifts and masks, as writeLvalue()
                    const bits = size * 8, sh = off * 8;
                    ulong mask = ((1UL << bits) - 1) << sh;
                    if (vty != Ty.i64) mask |= ~0UL << (8u << vty);
                    uint y = ext(Op.zext, vty, x, bits);
                    if (sh) y = binop(Op.shl, vty, y, konst(vty, sh));
                    const keep = vty == Ty.i64 ? ~mask : cast(uint)~mask;
                    writeVar(fo.var, cur, binop(Op.or, vty, binop(Op.and, vty, readVar(fo.var, cur), konst(vty, keep)), y));
                    return;
                }
                if (off || isFloat(vty) != isFloat(ty) || size != fo.size) break;
                writeVar(fo.var, cur, x);
                return;
            }
            case 2:
                if ((off == 0 || off == 8) && size == 8 && !isFloat(ty)) { writeVar(fo.var + off / 8, cur, x); return; }
                break;
            case 3:
            {
                const var = fieldVar(si, off, ty);
                if (var != none) { writeVar(var, cur, x); return; }
                break;
            }
            default:
                store(ty, Addr(frameAddr(si, 0), off), x);
                return;
        }
        bail("direct: local store");
    }

    /// The value of the lvalue lv, of type t
    V read(LV lv, Type t)
    {
        V r;
        const tt = ti(t);
        if (lv.si != none)
        {
            final switch (tt.kind)
            {
                case K.int_: case K.flt:
                    r.lo = readLocal(lv.si, lv.off, tt.ty, tt.size);
                    break;
                case K.pair:
                    r.lo = readLocal(lv.si, lv.off, Ty.i64, 8);
                    r.hi = readLocal(lv.si, lv.off + 8, Ty.i64, 8);
                    break;
                case K.agg:
                    r = readLocalAgg(lv.si, lv.off, tt.size);
                    break;
                case K.void_: case K.bad:
                    bail("direct: read type");
                    break;
            }
            return r;
        }
        final switch (tt.kind)
        {
            case K.int_: case K.flt: r.lo = load(tt.ty, lv.a); break;
            case K.pair: r.lo = load(Ty.i64, lv.a); r.hi = load(Ty.i64, Addr(lv.a.base, lv.a.off + 8)); break;
            case K.agg: r.lo = joinAddr(lv.a); r.addr = true; break;
            case K.void_: case K.bad: bail("direct: read type"); break;
        }
        return r;
    }

    /// `size` bytes at off of local si, an aggregate
    V readLocalAgg(uint si, uint off, uint size)
    {
        V r;
        auto fo = &frameObjs[si];
        if (fo.state == 0)
        {
            r.lo = frameAddr(si, 0);
            if (off) r.lo = joinAddr(Addr(r.lo, off));
            r.addr = true;
            return r;
        }
        if (fo.state == 3) return fieldsToMemory(si, off, size);
        if (off == 0 && size == fo.size)
        {
            r.lo = readVar(fo.var, cur);
            if (fo.state == 2) r.hi = readVar(fo.var + 1, cur);
            return r;
        }
        bail("direct: part of an aggregate variable");
        return r;
    }

    /// Assign v, of type t, to lv
    void write(LV lv, V v, Type t)
    {
        const tt = ti(t);
        if (lv.si != none)
        {
            final switch (tt.kind)
            {
                case K.int_: case K.flt:
                    writeLocal(lv.si, lv.off, tt.ty, tt.size, val(v.lo));
                    break;
                case K.pair:
                    writeLocal(lv.si, lv.off, Ty.i64, 8, val(v.lo));
                    writeLocal(lv.si, lv.off + 8, Ty.i64, 8, val(v.hi));
                    break;
                case K.agg:
                    writeLocalAgg(lv.si, lv.off, tt.size, v);
                    break;
                case K.void_: case K.bad:
                    bail("direct: write type");
                    break;
            }
            return;
        }
        final switch (tt.kind)
        {
            case K.int_: case K.flt: store(tt.ty, lv.a, val(v.lo)); break;
            case K.pair: store(Ty.i64, lv.a, val(v.lo)); store(Ty.i64, Addr(lv.a.base, lv.a.off + 8), val(v.hi)); break;
            case K.agg: aggStore(joinAddr(lv.a), v, tt.size); break;
            case K.void_: case K.bad: bail("direct: write type"); break;
        }
    }

    void writeLocalAgg(uint si, uint off, uint size, V v)
    {
        auto fo = &frameObjs[si];
        if (fo.state == 0)
        {
            aggStore(joinAddr(Addr(frameAddr(si, 0), off)), v, size);
            return;
        }
        if (fo.state == 3)
        {   // the fields from memory
            if (!v.addr) { v.lo = aggToMemory(v); v.hi = none; v.addr = true; }
            const a = splitAddr(v.lo);
            uint first, n;
            fieldRange(si, off, size, first, n);
            foreach (k; first .. first + n)
            {
                const f = fields[fo.fld + k];
                writeVar(fo.var + k, cur, load(f.ty, Addr(a.base, a.off + cast(int)(f.off - off))));
            }
            return;
        }
        if (off == 0 && size == fo.size)
        {
            aggToVar(fo.var, v, size);
            return;
        }
        bail("direct: store to part of an aggregate variable");
    }

    // ------------------------------------------------------------ expressions

    void effect(Expression e)
    {
        if (dbgLines) line(e.loc);
        value(e, true);
    }

    V value(Expression e, bool unused = false)
    {
        V r;
        if (bailed) return r;
        auto tb = e.type.toBasetype();
        switch (e.op)
        {
            case EXP.int64:
            {
                const t = ti(e.type);
                if (t.kind == K.int_) r.lo = konst(t.ty, cast(ulong)e.isIntegerExp().toInteger());
                else if (t.kind == K.pair) { r.lo = konst(Ty.i64, 0); r.hi = konst(Ty.i64, 0); }
                else bail("direct: integer type");
                return r;
            }
            case EXP.float64:
            {
                const t = ti(e.type);
                const x = e.isRealExp().value;
                if (t.ty == Ty.f32) { float f = cast(float)x; r.lo = konst(Ty.f32, *cast(uint*)&f); }
                else { double d = cast(double)x; r.lo = konst(Ty.f64, *cast(ulong*)&d); }
                return r;
            }
            case EXP.null_:
                r.lo = konst(Ty.i64, 0);
                if (tb.ty == Tarray) r.hi = konst(Ty.i64, 0);     // (length and pointer)
                return r;
            case EXP.variable:
            {
                auto v = e.isVarExp().var.isVarDeclaration();
                if (v.ident == Id.ctfe) { r.lo = konst(ti(e.type).ty, 0); return r; }
                return read(lvalue(e), e.type);
            }
            case EXP.dotVariable:
            case EXP.star:
            case EXP.index:
                return read(lvalue(e), e.type);
            case EXP.this_:
                if (tb.ty == Tstruct) return read(lvalue(e), e.type);
                r.lo = thisValue();
                return r;
            case EXP.address:
            {
                const lv = lvalue(e.isAddrExp().e1);
                if (lv.si != none) r.lo = joinAddr(Addr(frameAddr(lv.si, 0), lv.off));
                else r.lo = joinAddr(lv.a);
                return r;
            }
            case EXP.arrayLength:
                r.lo = val(value(e.isArrayLengthExp().e1).lo);
                return r;
            case EXP.slice:
            {
                auto se = e.isSliceExp();
                V a = value(se.e1);
                if (!se.lwr) return a;
                const p = se.e1.type.toBasetype().ty == Tarray ? val(a.hi) : val(a.lo);
                uint lo = index64(se.lwr), hi = index64(se.upr);
                const esz = tb.nextOf().size();
                r.lo = binop(Op.sub, Ty.i64, hi, lo);
                r.hi = isConst(lo) && constVal(lo) == 0 ? p :
                    binop(Op.add, Ty.i64, p, binop(Op.mul, Ty.i64, lo, konst(Ty.i64, esz)));
                return r;
            }
            case EXP.declaration:
            {
                auto v = e.isDeclarationExp().declaration.isVarDeclaration();
                if (v && v.isReference())
                {   // the local holds the address
                    const a = address(refInit(v).e2);
                    if (bailed) return r;
                    writeLocal(localIndex(symOf(v)), 0, Ty.i64, 8, a);
                    return r;
                }
                if (v && v._init && !isStaticLocal(v) && !(v.storage_class & STC.manifest))
                    if (auto ie = v._init.isExpInitializer()) effect(ie.exp);
                return r;
            }
            case EXP.assign: case EXP.construct: case EXP.blit:
            {
                auto ae = cast(AssignExp)e;
                if (ae.e1.type.toBasetype().ty == Tstruct && ae.e2.op == EXP.int64)
                {
                    zeroFill(ae.e1);
                    if (unused) return r;
                    return read(lvalue(ae.e1), ae.e1.type);
                }
                if (auto sle = ae.e2.isStructLiteralExp())
                {
                    structLit(ae.e1, sle);
                    if (unused) return r;
                    return read(lvalue(ae.e1), ae.e1.type);
                }
                V v = value(ae.e2);
                const lv = lvalue(ae.e1);
                if (bailed) return r;
                write(lv, v, ae.e1.type);
                return v;
            }
            case EXP.addAssign: case EXP.minAssign: case EXP.mulAssign: case EXP.divAssign: case EXP.modAssign:
            case EXP.andAssign: case EXP.orAssign: case EXP.xorAssign:
            case EXP.leftShiftAssign: case EXP.rightShiftAssign: case EXP.unsignedRightShiftAssign:
            case EXP.plusPlus: case EXP.minusMinus:
            {
                auto be = e.isBinExp();
                V rhs = value(be.e2);
                const lv = lvalue(be.e1);
                if (bailed) return r;
                V old = read(lv, be.e1.type);
                // in the type of the expression, which is that of the lvalue
                const t = ti(e.type);
                V nw;
                nw.lo = arith(opOf(e.op, be.e1.type), t, uns(be.e1.type) || uns(be.e2.type), val(old.lo), val(rhs.lo));
                write(lv, nw, be.e1.type);
                return (e.op == EXP.plusPlus || e.op == EXP.minusMinus) ? old : nw;
            }
            case EXP.add: case EXP.min: case EXP.mul: case EXP.div: case EXP.mod:
            case EXP.and: case EXP.or: case EXP.xor:
            case EXP.leftShift: case EXP.rightShift: case EXP.unsignedRightShift:
            {
                auto be = e.isBinExp();
                const a = value(be.e1), b = value(be.e2);
                if (bailed) return r;
                r.lo = arith(opOf(e.op, be.e1.type), ti(e.type), uns(be.e1.type) || uns(be.e2.type), val(a.lo), val(b.lo));
                return r;
            }
            case EXP.lessThan: case EXP.greaterThan: case EXP.lessOrEqual: case EXP.greaterOrEqual:
            case EXP.equal: case EXP.notEqual: case EXP.identity: case EXP.notIdentity:
                r.lo = compare(e.isBinExp());
                return r;
            case EXP.not:
                r.lo = notBool(condition(e.isNotExp().e1));
                return r;
            case EXP.andAnd: case EXP.orOr:
            {
                auto be = e.isBinExp();
                const j = newBlock();
                if (be.e2.type.toBasetype().ty == Tvoid)
                {
                    const mid = newBlock();
                    if (e.op == EXP.andAnd) branch(be.e1, mid, j); else branch(be.e1, j, mid);
                    sealBlock(mid); startBlock(mid);
                    effect(be.e2);
                    jumpTo(j);
                    sealBlock(j); startBlock(j);
                    return r;
                }
                const t = newBlock(), f = newBlock();
                branch(e, t, f);
                sealBlock(t); startBlock(t); jumpTo(j);
                sealBlock(f); startBlock(f); jumpTo(j);
                sealBlock(j); startBlock(j);
                r.lo = manualPhi(Ty.i32, j, konst(Ty.i32, 1), konst(Ty.i32, 0));
                return r;
            }
            case EXP.negate:
            {
                const t = ti(e.type);
                const a = val(value(e.isNegExp().e1).lo);
                if (t.kind == K.flt) r.lo = pure_(Op.fneg, t.ty, a, 0, 0);
                else r.lo = isConst(a) ? konst(t.ty, 0 - constVal(a)) : pure_(Op.neg, t.ty, a, 0, 0);
                return r;
            }
            case EXP.tilde:
            {
                const t = ti(e.type);
                const a = val(value(e.isComExp().e1).lo);
                r.lo = isConst(a) ? konst(t.ty, ~constVal(a)) : pure_(Op.not_, t.ty, a, 0, 0);
                return r;
            }
            case EXP.cast_:
            {
                auto ce = e.isCastExp();
                if (tb.ty == Tvoid) { effect(ce.e1); return r; }
                return convert(value(ce.e1), ce.e1.type, e.type);
            }
            case EXP.comma:
            {
                auto ce = e.isCommaExp();
                effect(ce.e1);
                return value(ce.e2, unused);
            }
            case EXP.question:
            {
                auto ce = e.isCondExp();
                const t = newBlock(), f = newBlock(), j = newBlock();
                branch(ce.econd, t, f);
                sealBlock(t); startBlock(t);
                V a = value(ce.e1, unused);
                jumpTo(j);
                sealBlock(f); startBlock(f);
                V b = value(ce.e2, unused);
                jumpTo(j);
                sealBlock(j); startBlock(j);
                if (bailed || unused || tb.ty == Tvoid) return r;
                const tt = ti(e.type);
                if (tt.kind == K.pair)
                {
                    r.lo = manualPhi(Ty.i64, j, val(a.lo), val(b.lo));
                    r.hi = manualPhi(Ty.i64, j, val(a.hi), val(b.hi));
                }
                else r.lo = manualPhi(tt.ty, j, val(a.lo), val(b.lo));
                return r;
            }
            case EXP.call:
                if (isRefCall(e.isCallExp()))
                    return read(lvalue(e), e.type);
                return call(e.isCallExp());
            case EXP.assert_:
            {
                if (irs.params.useAssert != CHECKENABLE.on) return r;
                auto ae = e.isAssertExp();
                const ok = newBlock(), fail = newBlock();
                branch(ae.e1, ok, fail);
                sealBlock(fail); startBlock(fail);
                emitRaw(Op.trap, Ty.none, 0, 0, 0, Fpinned);
                jumpTo(ok);         // (not reached)
                sealBlock(ok); startBlock(ok);
                return r;
            }
            case EXP.string_:
            {   // as StringExp.toElem() has it: the literal's symbol
                auto se = e.isStringExp();
                import dmd.glue.e2ir : stringExpSymbol;
                Symbol* si = stringExpSymbol(se);
                const p = globalAddress(si);
                if (tb.ty == Tarray)
                {
                    string str;
                    r.lo = konst(Ty.i64, cast(ulong)se.numberOfCodeUnits(0, str));
                    r.hi = p;
                }
                else
                    r.lo = p;
                return r;
            }
            case EXP.halt:
                emitRaw(Op.trap, Ty.none, 0, 0, 0, Fpinned);
                return r;
            case EXP.typeid_:
            {   // the address of the TypeInfo, as getTypeInfo() of e2ir makes it
                import dmd.dtemplate : isType;
                import dmd.glue.toobj : TypeInfo_toObjFile;
                auto t = isType(e.isTypeidExp().obj);
                TypeInfo_toObjFile(e, e.loc, t);
                const a = globalAddress(toSymbol(t.vtinfo));     // (not Windows: no DLL import)
                r.lo = t.vtinfo.offset ? binop(Op.add, Ty.i64, a, konst(Ty.i64, t.vtinfo.offset)) : a;
                return r;
            }
            default:
                bail("direct: expression");
                return r;
        }
    }

    /// The elem operator of op, as e2ir has it: >> is a logical shift of an unsigned left operand
    static uint opOf(EXP op, Type t1)
    {
        switch (op)
        {
            case EXP.add: case EXP.addAssign: case EXP.plusPlus: return OPadd;
            case EXP.min: case EXP.minAssign: case EXP.minusMinus: return OPmin;
            case EXP.mul: case EXP.mulAssign: return OPmul;
            case EXP.div: case EXP.divAssign: return OPdiv;
            case EXP.mod: case EXP.modAssign: return OPmod;
            case EXP.and: case EXP.andAssign: return OPand;
            case EXP.or: case EXP.orAssign: return OPor;
            case EXP.xor: case EXP.xorAssign: return OPxor;
            case EXP.leftShift: case EXP.leftShiftAssign: return OPshl;
            case EXP.rightShift: case EXP.rightShiftAssign: return t1.isUnsigned() ? OPshr : OPashr;
            case EXP.unsignedRightShift: case EXP.unsignedRightShiftAssign: return OPshr;
            default: assert(0);
        }
    }

    /// Convert v from type `from` to type `to`, as toElemCast() and the optimizer do
    V convert(V v, Type from, Type to)
    {
        V r;
        auto fb = from.toBasetype(), tb = to.toBasetype();
        const tf = ti(from), tt = ti(to);
        if (fb.ty == Tarray && tb.ty == Tpointer) { r.lo = val(v.hi); return r; }    // (lo is the length, hi the pointer)
        if (fb.ty == Tnull && tb.ty == Tarray) { r.lo = konst(Ty.i64, 0); r.hi = konst(Ty.i64, 0); return r; }
        if (fb.ty == Tarray || tb.ty == Tarray || fb.ty == Tclass || fb.ty == Tnull) return v;
        if (tb.ty == Tbool && fb.ty != Tbool)
        {
            r.lo = toBool(v, tf);
            return r;
        }
        const x = val(v.lo);
        if (tf.kind == K.int_ && tt.kind == K.int_)
        {
            if (tt.size > tf.size)
                r.lo = ext(uns(fb) ? Op.zext : Op.sext, tt.ty, x, tf.size * 8);
            else
                r.lo = isConst(x) ? konst(tt.ty, constVal(x)) : x;     // consumers use their own width
            return r;
        }
        if (tf.kind == K.int_ && tt.kind == K.flt)
        {
            uint a = x;
            if (tf.size < 4) a = ext(uns(fb) ? Op.zext : Op.sext, Ty.i32, a, tf.size * 8);
            if (tf.size == 8)
            {
                if (uns(fb)) r.lo = pure_(Op.u2f, Ty.f64, a, 0, 0);
                else r.lo = pure_(Op.i2f, Ty.f64, a, 0, 64);
                // by way of double, as OPs64_d then OPd_f
                if (tt.ty == Ty.f32) r.lo = pure_(Op.cvtff, Ty.f32, r.lo, 0, 0);
                return r;
            }
            if (tf.size == 4 && uns(fb))
            {
                a = ext(Op.zext, Ty.i64, a, 32);
                r.lo = pure_(Op.i2f, tt.ty, a, 0, 64);
                return r;
            }
            r.lo = pure_(Op.i2f, tt.ty, a, 0, 32);
            return r;
        }
        if (tf.kind == K.flt && tt.kind == K.flt)
        {
            r.lo = tf.ty == tt.ty ? x : pure_(Op.cvtff, tt.ty, x, 0, 0);
            return r;
        }
        if (tf.kind == K.flt && tt.kind == K.int_)
        {
            const isf = tf.ty == Ty.f32;
            if (tt.size == 8 && uns(tb)) r.lo = pure_(Op.f2u, Ty.i64, x, 0, isf);
            else if (tt.size == 4 && uns(tb)) r.lo = pure_(Op.f2i, Ty.i64, x, 0, isf);
            else r.lo = pure_(Op.f2i, tt.size == 8 ? Ty.i64 : Ty.i32, x, 0, isf);
            return r;
        }
        bail("direct: conversion");
        return r;
    }

    /// Construct the struct lvalue e1 from the literal sle
    /// write zeros over the whole of a struct lvalue
    void zeroLv(LV lv, Type t)
    {
        const size = cast(uint)t.size();
        const tt = ti(t);
        V z;
        if (tt.kind == K.int_ || tt.kind == K.flt)
            z.lo = konst(tt.ty, 0);
        else if (tt.kind == K.pair)
        {
            z.lo = konst(Ty.i64, 0); z.hi = konst(Ty.i64, 0);
        }
        else if (size <= 16 && size % 8 == 0)
        {
            z.lo = konst(Ty.i64, 0);
            if (size == 16) z.hi = konst(Ty.i64, 0);
        }
        else
        {
            const tmp = newTemp((size + 7) & ~7);
            const fa = frameAddr(tmp, 0);
            foreach (k; 0 .. (size + 7) / 8) store(Ty.i64, Addr(fa, k * 8), konst(Ty.i64, 0));
            z.lo = fa; z.addr = true;
        }
        write(lv, z, t);
    }

    void zeroFill(Expression e1)
    {
        const lv = lvalue(e1);
        if (bailed) return;
        zeroLv(lv, e1.type);
    }

    void structLit(Expression e1, StructLiteralExp sle)
    {
        auto sd = sle.sd;
        const lv = lvalue(e1);
        if (bailed) return;
        const size = cast(uint)sd.structsize;
        // zeros first where no field is, and for the fields without an element
        bool holes = false;
        uint end = 0;
        foreach (i, v; sd.fields)
        {
            if (v.offset != end || !(*sle.elements)[i]) holes = true;
            end = v.offset + cast(uint)v.type.size();
        }
        if (end != size) holes = true;
        if (holes) zeroLv(lv, e1.type);
        foreach (i, v; sd.fields)
        {
            auto el = (*sle.elements)[i];
            if (!el) continue;
            V x = value(el);
            if (bailed) return;
            LV f = lv;
            if (f.si != none) f.off += v.offset; else f.a.off += v.offset;
            write(f, x, v.type);
        }
    }

    // ------------------------------------------------------------ calls

    static bool isRefCall(CallExp ce)
    {
        auto tf = ce.f ? ce.f.type.toBasetype().isTypeFunction() : null;
        return tf && tf.isRef;
    }

    /// The address of lvalue e
    uint address(Expression e)
    {
        const lv = lvalue(e);
        return lv.si != none ? joinAddr(Addr(frameAddr(lv.si, 0), lv.off)) : joinAddr(lv.a);
    }

    static bool isVirtualCall(CallExp ce)
    {
        auto f = ce.f;
        return ce.e1.op == EXP.dotVariable && f.isVirtual() && !ce.directcall && !f.isFinalFunc();
    }

    V call(CallExp ce)
    {
        V r;
        FuncDeclaration f = ce.f;
        auto tf = f.type.toBasetype().isTypeFunction();
        Symbol* sf = toSymbol(f);
        const tyf = tybasic(sf.Stype.Tty);
        const leftToRight = tyrevfunc(sf.Stype.Tty) != 0;
        const n = ce.arguments ? ce.arguments.length : 0;

        // the arguments, left to right
        const pbase = paramTmp.n;
        uint thisv = none;
        if (f.isNested())
        {   // the context, passed where `this` is
            EV ev;
            if (!ethis(f, f.toParentLocal(), null, true, ev)) { bail("direct: nested call"); return r; }
            thisv = evValue(ev);
        }
        if (auto dv = ce.e1.isDotVarExp())
        {
            auto t = dv.e1.type.toBasetype();
            if (t.ty == Tstruct)
            {
                const lv = lvalue(dv.e1);
                thisv = lv.si != none ? joinAddr(Addr(frameAddr(lv.si, 0), lv.off)) : joinAddr(lv.a);
            }
            else thisv = val(value(dv.e1).lo);
        }
        const osx = a64 && target.os == target.OS.OSX;
        foreach (i; 0 .. n)
        {
            auto arg = (*ce.arguments)[i];
            auto p = tf.parameterList[i];
            CallArg a;
            if (p.isReference())
            {
                const lv = lvalue(arg);
                a.pre.lo = lv.si != none ? joinAddr(Addr(frameAddr(lv.si, 0), lv.off)) : joinAddr(lv.a);
                a.ety = TYnptr;
                a.psize = 8; a.alsize = 8;
            }
            else if (nonPod(arg.type))
            {   // a struct that is not POD (a nested one) is passed as the address of a copy (ISX64REF in e2ir)
                const x = value(arg);
                if (bailed) { paramTmp.n = pbase; return r; }
                LV lv;
                lv.si = newTemp((ti(arg.type).size + 7) & ~7);
                write(lv, x, arg.type);
                a.pre.lo = frameAddr(lv.si, 0);
                a.ety = TYnptr;
                a.psize = 8; a.alsize = 8;
            }
            else
            {
                a.pre = value(arg);
                a.ety = totym(arg.type);
                a.et = typeOf(arg.type);
                const t = ti(arg.type);
                if (t.kind == K.agg)
                {   // (an aggregate in memory is copied, as the stack copy is made after all are evaluated)
                    if (!a.pre.addr) { }
                    else
                    {
                        const tmp = frameAddr(newTemp((t.size + 7) & ~7), 0);
                        aggStore(tmp, a.pre, t.size);
                        a.pre.lo = tmp;
                    }
                    a.psize = t.size;
                }
                else if (!osx && t.kind == K.int_ && t.size < 4)
                {   // integral promotion, as callfunc() makes it
                    a.pre.lo = widen(val(a.pre.lo), a.ety, t.ty);
                    a.ety = TYint;
                }
                if (t.kind != K.agg)
                    a.psize = tysize(a.ety);
                // as el_alignsize() has it
                a.alsize = tyalignsize(a.ety);
                if (a.alsize == cast(uint)-1) a.alsize = cast(uint)type_alignsize(a.et);
            }
            if (bailed) { paramTmp.n = pbase; return r; }
            paramTmp.push(a);
        }
        if (!leftToRight && paramTmp.n - pbase > 1)
        {   // right to left: the list is reversed (the values are made already)
            for (uint i = pbase, j = paramTmp.n - 1; i < j; i++, j--)
            {
                auto t = paramTmp[i]; paramTmp[i] = paramTmp[j]; paramTmp[j] = t;
            }
        }
        if (thisv != none)
        {
            CallArg a;
            a.pre.lo = thisv; a.ety = TYnptr; a.psize = 8; a.alsize = 8;
            paramTmp.push(a);
        }
        CallDesc cd;
        cd.sf = sf; cd.tyf = tyf;
        if (isVirtualCall(ce))
        {   // *(*this + vtblIndex * 8)
            const vptr = load(Ty.i64, Addr(thisv, 0));
            cd.sf = null;
            cd.target = load(Ty.i64, Addr(vptr, cast(int)(ce.f.vtblIndex * 8)));
            cd.indirect = true;
        }
        cd.unary = paramTmp.n == pbase;
        cd.numParams = 0;       // (as e.numParams: non-zero only for a variadic callee, which is not lowered here)
        if (tf.isRef)
        {   // the address of the result
            cd.rty = TYnptr; cd.rt = typeOf(Type.tvoidptr); cd.rti = ti(Type.tvoidptr);
        }
        else
        {
            cd.rty = totym(ce.type); cd.rt = typeOf(ce.type); cd.rti = ti(ce.type);
        }
        return callCore(cd, pbase);
    }
}

/* Is loop condition e a comparison with a constant, or with a variable initialized with one (the
 * limit of foreach over a range)? The kernel unrolls loops that run a constant number of times
 * before it rotates loops, and takes only those it has not rotated yet, so these are left to it.
 */
public bool constantBound(Expression e)
{
    import dmd.init : ExpInitializer;
    if (e.op != EXP.lessThan && e.op != EXP.lessOrEqual && e.op != EXP.greaterThan && e.op != EXP.greaterOrEqual &&
        e.op != EXP.equal && e.op != EXP.notEqual) return false;
    static bool constant(Expression x)
    {
        while (x.op == EXP.cast_) x = x.isCastExp().e1;
        if (x.isConst()) return true;
        if (auto ve = x.isVarExp())
            if (auto v = ve.var.isVarDeclaration())
                if (v._init)
                    if (auto ei = v._init.isExpInitializer())
                    {
                        auto ie = ei.exp;
                        if (ie.op == EXP.construct || ie.op == EXP.blit || ie.op == EXP.assign)
                            ie = ie.isBinExp().e2;      // (a construction `limit = 4`)
                        while (ie.op == EXP.cast_) ie = ie.isCastExp().e1;
                        return ie.isConst() != 0;
                    }
        return false;
    }
    auto be = e.isBinExp();
    return constant(be.e1) || constant(be.e2);
}
