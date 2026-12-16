/**
 * Fast front-end semantic for simple expressions in function bodies.
 *
 * Types expression trees made only of local scalar variables, literals,
 * arithmetic, comparisons and assignments in one pass, building exactly
 * the typed tree that the generic `expressionSemantic` builds. Anything
 * outside that set makes it give up and the generic path takes over.
 *
 * A subtree is changed only once all of its operands were typed, and then
 * exactly as the generic path would type it, so the generic path can take
 * over from any point: it skips subtrees that are done.
 *
 * `DMD_NOFSEM=1` turns it off.
 *
 * Copyright:   Copyright (C) 1999-2026 by The D Language Foundation, All Rights Reserved
 * License:     $(LINK2 https://www.boost.org/LICENSE_1_0.txt, Boost License 1.0)
 * Source:      $(LINK2 https://github.com/dlang/dmd/blob/master/compiler/src/dmd/fsem.d, _fsem.d)
 */

module dmd.fsem;

import dmd.astenums;
import dmd.declaration;
import dmd.dscope;
import dmd.id : Id;
import dmd.dsymbol;
import dmd.dsymbolsem : search;
import dmd.aggregate;
import dmd.dstruct;
import dmd.dclass;
import dmd.func;
import dmd.funcsem : isVirtual;
import dmd.expression;
import dmd.mtype;
import dmd.typesem : mutableOf, constOf, addMod, toBasetype, nextOf;
import dmd.tokens;
import dmd.hdrgen : EXPtoString;
import dmd.location;
import dmd.optimize : optimize;

__gshared byte fsemState;   // 0 unknown, 1 on, 2 off

/// Whether the fast path is enabled (`DMD_NOFSEM=1` turns it off).
bool fsemOn()
{
    if (fsemState == 0)
    {
        import core.stdc.stdlib : getenv;
        fsemState = getenv("DMD_NOFSEM") ? 2 : 1;
        if (auto st = getenv("DMD_FSEMSTATS"))
            stats = st[0] == '2' ? 2 : 1;
        check = getenv("DMD_FSEMCHECK") !is null;
        skipInstances = getenv("DMD_FSEMINST") is null;
        if (stats)
        {
            import core.stdc.stdlib : atexit;
            atexit(&dumpStats);
        }
    }
    return fsemState == 1;
}

/// Set while typing a tree when it holds something `optimize` may change.
private __gshared bool needOptimize;
private __gshared int depth;
private __gshared uint callsTyped;     // calls typed so far
private __gshared bool nestedSeen;     // the generic path came back to the fast path

/***************************************
 * Try to type `e` in one pass.
 * Returns: the typed expression, or null if `e` needs the generic path
 *  (some of its subtrees may be typed then, exactly as the generic path
 *  types them).
 */
Expression fastSemantic(Expression e, Scope* sc)
{
    if (!sc || !sc.func || sc.intypeof || sc.condition || sc.inCfile || sc.parent !is sc.func ||
        sc.contract != Contract.none || inInstance(sc.func))
    {
        if (stats)
            note(e.op, 1);
        return null;
    }
    // the generic functions the fast path calls may come back here: then the
    // outer tree is not simple
    const nested = depth > 0;
    const savedFailOp = failOp;
    const savedWhy = failWhy, savedKind = failKind;
    depth++;
    scope (exit)
    {
        depth--;
        failOp = savedFailOp;
        failWhy = savedWhy;
        failKind = savedKind;
        if (nested)
        {
            needOptimize = true;
            nestedSeen = true;
        }
    }
    needOptimize = false;
    if (!nested)
        nestedSeen = false;
    failOp = EXP.reserved;
    failWhy = null;
    failKind = null;
    Expression copy = check && e.op != EXP.declaration && copyable(e) ? e.syntaxCopy() : null;
    if (copy)
    {
        // syntaxCopy drops the flag the assignment set before semantic
        if (auto ae = e.isArrayExp())
            copy.isArrayExp().modifiable = ae.modifiable;
        else if (auto ie = e.isIndexExp())
            copy.isIndexExp().modifiable = ie.modifiable;
    }
    const calls0 = callsTyped;
    auto r = fexp(e, sc);
    if (r && copy && r.op != EXP.error)
        r = checkResult(r, copy, sc);
    if (r && !needOptimize && !nestedSeen && !nested && r.op != EXP.error && (kindTab[r.type.ty] || r.type.ty == Tvoid))
    {
        r.fastSimple = true;
        r.fastNoThrow = callsTyped == calls0;
    }
    if (stats)
    {
        if (r)
            note(e.op, 0);
        else
        {
            note(failOp == EXP.reserved ? e.op : failOp, 2);
            noteWhy(failOp == EXP.reserved ? e.op : failOp);
        }
    }
    return r;
}

/// Whether the fast path could type `e` at all: calls and member
/// accesses the generic path built already resolved are left to it
bool fsemWorth(Expression e)
{
    switch (e.op)
    {
    case EXP.call:
    {
        auto ce = e.isCallExp();
        return !ce.f && (ce.e1.op == EXP.identifier || ce.e1.op == EXP.dotIdentifier);
    }
    case EXP.dotVariable:
    {
        auto v = e.isDotVarExp().var.isVarDeclaration();
        return v && v.type && readType(v.type);
    }
    default:
        return true;
    }
}

private __gshared FuncDeclaration lastFd;
private __gshared bool lastIn;

/// Forget what the fast path caches about the current session (for deinitializeDMD)
public void deinitializeFsem()
{
    lastFd = null;
    lastIn = false;
    lastField = null;
    cache = SearchCache.init;
}

/// Whether the fast path skips the body of fd: template instances (unless
/// DMD_FSEMINST=1) (cached for the last function asked)
private bool inInstance(FuncDeclaration fd)
{
    if (fd !is lastFd)
    {
        lastFd = fd;
        lastIn = skipInstances && fd.isInstantiated() !is null;
    }
    return lastIn;
}

/* DMD_FSEMCHECK=1: type a copy of each tree the fast path typed with the
 * generic path too and report any difference (the generic result is used then)
 */
private __gshared bool check, quiet;
private __gshared bool skipInstances;

private Expression checkResult(Expression r, Expression copy, Scope* sc)
{
    import core.stdc.stdio : fprintf, stderr;
    import dmd.expressionsem : expressionSemantic;
    fsemState = 2;
    const simple = !needOptimize;
    auto g = copy.expressionSemantic(sc);
    const(char)* before = g.toChars();
    bool ok;
    if (simple)
    {
        // nothing will fold the fast tree: it must be the folded generic one
        g = g.optimize(WANTvalue);
        ok = same(r, g);
    }
    else
    {
        quiet = true;
        ok = same(r, g);
        quiet = false;
        if (!ok)
        {
            // the fast path left folding to optimize(): compare folded trees
            r = r.optimize(WANTvalue);
            g = g.optimize(WANTvalue);
            ok = same(r, g);
        }
    }
    fsemState = 1;
    if (ok)
        return r;
    fprintf(stderr, "FSEMCHECK %s: fast `%s` generic `%s`\n", r.loc.toChars(), r.toChars(), before);
    dumpTree(r, 1);
    dumpTree(g, 1);
    return g;
}

/// Whether syntaxCopy is safe on `e`: only the shapes the fast path knows
/// (a tree holding analysed declarations cannot be copied)
private bool copyable(Expression e)
{
    switch (e.op)
    {
    case EXP.int64, EXP.float64, EXP.identifier, EXP.variable, EXP.this_:
        return true;
    case EXP.call:
    {
        auto ce = e.isCallExp();
        if (!copyable(ce.e1))
            return false;
        if (ce.arguments)
            foreach (a; *ce.arguments)
                if (!a || !copyable(a))
                    return false;
        return true;
    }
    case EXP.array:
    {
        auto ae = e.isArrayExp();
        if (ae.arguments)
            foreach (a; *ae.arguments)
                if (!a || !copyable(a))
                    return false;
        return copyable(ae.e1);
    }
    case EXP.question:
    {
        auto ce = e.isCondExp();
        return copyable(ce.econd) && copyable(ce.e1) && copyable(ce.e2);
    }
    case EXP.declaration, EXP.function_, EXP.comma, EXP.type, EXP.typeid_, EXP.new_, EXP.newAnonymousClass:
        return false;
    default:
        if (auto be = e.isBinExp())
            return copyable(be.e1) && copyable(be.e2);
        if (auto ue = e.isUnaExp())
            return copyable(ue.e1);
        return false;
    }
}

private void dumpTree(Expression e, int depth)
{
    import core.stdc.stdio : fprintf, stderr;
    fprintf(stderr, "%*s%p %s : %s  %s\n", depth * 2, "".ptr, e, EXPtoString(e.op).ptr,
        e.type ? e.type.toChars() : "null", e.toChars());
    if (auto be = e.isBinExp())
    {
        dumpTree(be.e1, depth + 1);
        dumpTree(be.e2, depth + 1);
    }
    else if (auto ue = e.isUnaExp())
        dumpTree(ue.e1, depth + 1);
}

/// Whether two typed trees are the same.
private bool same(Expression a, Expression b)
{
    const r = same2(a, b);
    if (!r && !quiet)
    {
        import core.stdc.stdio : fprintf, stderr;
        fprintf(stderr, "  differ at %p %s (%s) vs %p %s (%s)\n", a, a.toChars(), a.type ? a.type.toChars() : "null".ptr, b,
            b.toChars(), b.type ? b.type.toChars() : "null".ptr);
    }
    return r;
}

private bool same2(Expression a, Expression b)
{
    if (a.op != b.op || !a.type || !b.type || !a.type.equals(b.type))
        return false;
    if (auto ia = a.isIndexExp())
    {
        auto ib = b.isIndexExp();
        if (ia.modifiable != ib.modifiable || ia.indexIsInBounds != ib.indexIsInBounds || ia.lengthVar !is ib.lengthVar)
        {
            import core.stdc.stdio : fprintf, stderr;
            fprintf(stderr, "  index fields %d/%d %d/%d %p/%p\n", ia.modifiable, ib.modifiable,
                ia.indexIsInBounds, ib.indexIsInBounds, ia.lengthVar, ib.lengthVar);
            return false;
        }
    }
    switch (a.op)
    {
    case EXP.int64:
        return a.isIntegerExp().getInteger() == b.isIntegerExp().getInteger();
    case EXP.float64:
        return a.isRealExp().value is b.isRealExp().value || a.isRealExp().value == b.isRealExp().value;
    case EXP.variable:
        return a.isVarExp().var is b.isVarExp().var;
    case EXP.this_:
        return a.isThisExp().var is b.isThisExp().var;
    case EXP.dotVariable:
        return a.isDotVarExp().var is b.isDotVarExp().var && same(a.isDotVarExp().e1, b.isDotVarExp().e1);
    case EXP.cast_:
        if (!a.isCastExp().to.equals(b.isCastExp().to))
            return false;
        return same(a.isCastExp().e1, b.isCastExp().e1);
    case EXP.call:
    {
        auto ca = a.isCallExp(), cb = b.isCallExp();
        if (ca.f !is cb.f || !same(ca.e1, cb.e1))
            return false;
        const na = ca.arguments ? ca.arguments.length : 0;
        const nb = cb.arguments ? cb.arguments.length : 0;
        if (na != nb)
            return false;
        foreach (i; 0 .. na)
            if (!same((*ca.arguments)[i], (*cb.arguments)[i]))
                return false;
        return true;
    }
    default:
        break;
    }
    if (auto ba = a.isBinExp())
        return same(ba.e1, b.isBinExp().e1) && same(ba.e2, b.isBinExp().e2);
    if (auto ua = a.isUnaExp())
        return same(ua.e1, b.isUnaExp().e1);
    return false;
}

/* DMD_FSEMSTATS=1: per expression kind, how often the fast path typed a tree
 * rooted there, how often it was not tried, and which kind made it give up
 */
private __gshared int stats;
private __gshared EXP failOp;
private __gshared uint[3][EXP.max + 1] statCount;


private void note(EXP op, int k)
{
    statCount[op][k]++;
}

private __gshared uint[8] declWhy;
private immutable string[8] declWhyText = ["done/scope", "storage class", "scope attributes",
    "inferred type", "type", "initializer", "conflict/shadow", "conversion"];

private Expression why(int n)
{
    declWhy[n]++;
    return null;
}

/// Why the fast path gave up on the node `failOp` (stats only)
private __gshared const(char)* failWhy, failKind;

private struct WhyCount { EXP op; const(char)* why, kind; uint n; }
private __gshared WhyCount[256] whyCount;
private __gshared uint nWhy;

private void noteWhy(EXP op)
{
    if (!failWhy)
        return;
    foreach (ref w; whyCount[0 .. nWhy])
        if (w.op == op && w.why is failWhy && w.kind is failKind)
        {
            w.n++;
            return;
        }
    if (nWhy < whyCount.length)
        whyCount[nWhy++] = WhyCount(op, failWhy, failKind, 1);
}

/// A word for the kind of type `t` (stats only)
const(char)* typeKind(Type t)
{
    if (!t)
        return "no type";
    auto u = unqual(t);
    if (u && scalarType2(u))
        return "scalar";
    switch (t.toBasetype().ty)
    {
    case Tclass: return "class";
    case Tpointer: return "pointer";
    case Tstruct:
        if (t.ty == Tenum) return "enum struct";
        if (plainStruct(t)) return t.mod ? "struct (qualified)" : "struct";
        {
            auto sd = t.toBasetype().isTypeStruct().sym;
            return sd.aliasthis ? "struct (alias this)" : sd.errors ? "struct (errors)" :
                sd.semanticRun < PASS.semanticdone ? "struct (semantic not done)" : "struct (size not done)";
        }
    case Tarray: return scalarSlice(t) ? "slice of scalars" : "slice";
    case Tsarray: return "static array";
    case Taarray: return "assoc array";
    case Tdelegate: return "delegate";
    case Tfunction: return "function";
    case Tenum: return "enum";
    case Tvoid: return "void";
    case Tbool, Tint8, Tuns8, Tint16, Tuns16, Tint32, Tuns32, Tint64, Tuns64,
         Tchar, Twchar, Tdchar, Tfloat32, Tfloat64, Tfloat80:
        return t.ty == Tenum ? "enum" : t.mod & MODFlags.shared_ ? "shared scalar" :
            t.mod & MODFlags.wild ? "inout scalar" : "other scalar";
    default: return "other";
    }
}

/// Records the first node kind the fast path does not handle.
private Expression fail(Expression e, const(char)* why = null, const(char)* kind = null)
{
    if (failOp == EXP.reserved)
    {
        failOp = e.op;
        if (stats)
        {
            failWhy = why;
            failKind = kind;
        }
        if (stats > 1)
        {
            import core.stdc.stdio : printf;
            printf("FSEMFAIL %s %s\n", EXPtoString(e.op).ptr, e.toChars());
        }
    }
    return null;
}

extern (C) private void dumpStats()
{
    import core.stdc.stdio : fprintf, stderr;
    foreach (i, c; statCount)
        if (c[0] || c[1] || c[2])
            fprintf(stderr, "FSEM %-24s typed %8u  untried %8u  gave up %8u\n",
                EXPtoString(cast(EXP)i).ptr, c[0], c[1], c[2]);
    foreach (ref w; whyCount[0 .. nWhy])
        fprintf(stderr, "FSEM why %-12s %-34s %-20s %8u\n", EXPtoString(w.op).ptr, w.why,
            w.kind ? w.kind : "", w.n);
    foreach (i, c; declWhy)
        if (c)
            fprintf(stderr, "FSEM declaration: %-20s %8u\n", declWhyText[i].ptr, c);
}

private:

/* Kinds of the basic types, by `ty`: a type has the kind only if it is the
 * one mutable basic type object of its `ty` (`Type.basic[ty]`)
 */
enum : ubyte { kArith = 1, kIntegral = 2, kSmall = 4, kBool = 8 }
immutable ubyte[TMAX] kindTab = () {
    ubyte[TMAX] a;
    foreach (ty; [Tint32, Tuns32, Tint64, Tuns64])
        a[ty] = kArith | kIntegral;
    a[Tfloat32] = a[Tfloat64] = kArith;
    foreach (ty; [Tint8, Tuns8, Tint16, Tuns16, Tchar, Twchar, Tdchar])
        a[ty] = kSmall;
    a[Tbool] = kBool;
    return a;
}();

pragma(inline, true) bool isKind(Type t, ubyte k)
{
    const ty = t.ty;
    return (kindTab[ty] & k) && t is Type.basic[ty];
}

/// Whether `t` is a scalar type the fast path does arithmetic on: no
/// integral promotion is needed.
bool arithType(Type t) { return isKind(t, kArith); }

bool integralType(Type t) { return isKind(t, kIntegral); }

/// Mutable scalar types a local may have for the fast path.
bool localType(Type t) { return isKind(t, kArith | kBool); }

/// A scalar type: `localType` or a small integral (which arithmetic promotes)
bool scalarType2(Type t) { return isKind(t, kArith | kBool | kSmall); }

/// `t` without const/immutable, for the scalar types of `localType`.
Type unqual(Type t)
{
    if (!t.mod)
        return t;
    if (t.mod != MODFlags.const_ && t.mod != MODFlags.immutable_)
        return null;
    if (kindTab[t.ty] && t.deco)
        return Type.basic[t.ty];    // (what mutableOf() returns for a merged basic type)
    return t.mutableOf();
}

/// A struct type the fast path takes values of (for field access).
StructDeclaration plainStruct(Type t)
{
    auto ts = t.isTypeStruct();
    if (!ts)
        return null;
    auto sd = ts.sym;
    if (sd.semanticRun < PASS.semanticdone || sd.errors || sd.sizeok != Sizeok.done)
        return null;
    return sd;
}

/// A dynamic array type of scalars.
bool scalarSlice(Type t)
{
    auto ta = t.isTypeDArray();
    if (!ta)
        return false;
    auto n = ta.next;
    if (!kindTab[n.ty])
        return false;
    auto u = unqual(n);
    return u && scalarType2(u);
}

/// Types of variables the fast path reads: scalars (possibly const),
/// plain structs and slices of scalars.
bool valueType(Type t)
{
    if (kindTab[t.ty])
    {
        auto u = unqual(t);
        return u && scalarType2(u);
    }
    return plainStruct(t) || scalarSlice(t);
}

/// A class the fast path reads fields of through a reference
ClassDeclaration plainClass(Type t)
{
    auto tc = t.isTypeClass();
    if (!tc)
        return null;
    auto cd = tc.sym;
    if (cd.isInterfaceDeclaration() || cd.classKind != ClassKind.d || cd.semanticRun < PASS.semanticdone ||
        cd.errors || cd.sizeok != Sizeok.done)
        return null;
    return cd;
}

/// The struct or class whose fields `e1.v` reads, for a receiver of type `t`
AggregateDeclaration plainAgg(Type t)
{
    if (t.mod & (MODFlags.shared_ | MODFlags.wild))
        return null;
    if (auto sd = plainStruct(t))
        return sd;
    return plainClass(t);
}

/// Types the fast path reads (as an operand of something it types): the
/// value types, slices, static arrays of them, class references, pointers
bool readType(Type t)
{
    if (t.mod & (MODFlags.shared_ | MODFlags.wild))
        return false;
    if (valueType(t))
        return true;
    switch (t.ty)
    {
    case Tarray, Tpointer:
        return !(t.nextOf().mod & (MODFlags.shared_ | MODFlags.wild));
    case Tsarray:
        return readType(t.nextOf());
    case Tclass:
        return plainClass(t) !is null;
    default:
        return false;
    }
}

/// Whether `v` is a local scalar variable of the function being compiled
/// that the fast path may read.
bool okVar(VarDeclaration v, Scope* sc)
{
    if (!v || v.parent !is sc.parent || !v.type || v.semanticRun < PASS.semanticdone || v.errors)
        return false;
    if (!readType(v.type))
        return false;
    if (v.storage_class & (STC.templateparameter | STC.manifest | STC.out_ | STC.lazy_ |
                           STC.deprecated_ | STC.disable | STC.system | STC.field | STC.shared_ | STC.gshared |
                           STC.static_ | STC.tls | STC.extern_))
        return false;
    // (v.parent is a function, so v is no field: isThis() is null)
    if (v.inuse || v.aliasTuple || v.isDataseg())
        return false;
    if (v.userAttribDecl)   // could hold `deprecated`
        return false;
    return true;
}

/// Why okVar turns `v` down (stats only)
const(char)* varWhy(VarDeclaration v, Scope* sc)
{
    if (!v) return "not a variable";
    if (v.storage_class & STC.manifest) return "manifest constant";
    if (v.isDataseg() || v.storage_class & (STC.static_ | STC.tls | STC.gshared | STC.extern_ | STC.shared_))
        return "global/static";
    if (v.isThis()) return "field";
    if (v.parent !is sc.parent) return "outer function's local";
    if (!v.type || v.semanticRun < PASS.semanticdone || v.errors) return "not analysed";
    if (!valueType(v.type)) return "type";
    if (v.storage_class & (STC.templateparameter | STC.out_ | STC.lazy_)) return "out/lazy/template parameter";
    return "attributes";
}

/// Why an identifier is not a local or a field (stats only)
const(char)* identWhy(IdentifierExp ie, Scope* sc, ref const(char)* kind)
{
    if (ie.ident == Id.dollar) return "$";
    Dsymbol scopesym;
    Dsymbol s = sc.search(ie.loc, ie.ident, scopesym);
    if (!s) return "not found";
    if (scopesym.isWithScopeSymbol()) return "with";
    if (auto v = s.isVarDeclaration())
    {
        if (v.isField() && !(v.storage_class & STC.static_))
        {
            kind = typeKind(v.type);
            auto fd = sc.func;
            if (fd.isMemberLocal() && fd.isMemberLocal().isClassDeclaration()) return "field of class this";
            if (fd.isNested()) return "field, nested function";
            return "field of struct this";
        }
        auto w = varWhy(v, sc);
        if (w[0] == 't' && w[1] == 'y') kind = typeKind(v.type);
        return w;
    }
    if (s.isFuncDeclaration() || s.isOverloadSet() || s.isFuncAliasDeclaration()) return "function";
    if (s.isTemplateDeclaration()) return "template";
    if (s.isEnumMember()) return "enum member";
    if (s.isAggregateDeclaration() || s.isEnumDeclaration()) return "type";
    if (s.isAliasDeclaration()) return "alias";
    if (s.isImport() || s.isModule() || s.isPackage()) return "module";
    if (s.isTupleDeclaration()) return "tuple";
    return "other symbol";
}

/// The local variable an identifier names, or null.
VarDeclaration localVar(IdentifierExp ie, Scope* sc)
{
    if (ie.rvalue || ie.ident == Id.dollar)
        return null;    // (`$` is the length of the array the generic path is indexing)
    Dsymbol scopesym;
    Dsymbol s = sc.search(ie.loc, ie.ident, scopesym);
    // the generic path searches again if this gives up: let it reuse the result
    cache = SearchCache(ie, sc, s, scopesym, symtabEpoch);
    if (!s || s.errors || scopesym.isWithScopeSymbol() || scopesym.isArrayScopeSymbol())
        return null;
    auto v = s.isVarDeclaration();
    if (v && v.isField() && !(v.storage_class & STC.static_))
    {
        lastField = v;
        return null;
    }
    return okVar(v, sc) ? v : null;
}

/// Set by `localVar` when the identifier names a field.
__gshared VarDeclaration lastField;

/// `this` of the struct member function being compiled, or null.
Expression thisExp(Loc loc, Scope* sc)
{
    auto fd = sc.func;
    if (!fd.vthis || fd.isNested() || !fd.isThis())
        return null;
    auto ad = fd.isMemberLocal();
    if (auto cd = ad ? ad.isClassDeclaration() : null)
    {
        if (cd.isNested() || !plainClass(cd.type) || fd.vthis.type.mod & (MODFlags.shared_ | MODFlags.wild))
            return null;
        auto te = new ThisExp(loc);
        te.var = fd.vthis;
        te.type = fd.vthis.type;
        return te;
    }
    auto sd = ad ? ad.isStructDeclaration() : null;
    if (!sd || sd.isNested() || !plainStruct(sd.type))
        return null;
    auto te = new ThisExp(loc);
    te.var = fd.vthis;
    te.type = sd.type.addMod(fd.vthis.type.mod);
    return te;
}

/// A field of a struct the fast path reads: a scalar of a plain struct.
bool okField(VarDeclaration v, AggregateDeclaration ad, Scope* sc)
{
    if (!v.isField() || !fieldOf(v, ad) || v.isBitFieldDeclaration() || !v.type || v.errors ||
        v.semanticRun < PASS.semanticdone)
        return false;
    if (v.storage_class & (STC.deprecated_ | STC.disable | STC.system | STC.static_ | STC.manifest | STC.ref_))
        return false;
    if (v.userAttribDecl || v.aliasTuple || sc && !fieldVisible(v, sc))
        return false;
    return readType(v.type);
}

/// Whether `v` is declared in `ad` (or, for a class, in a base class)
bool fieldOf(VarDeclaration v, AggregateDeclaration ad)
{
    auto p = v.toParent();
    if (p is ad)
        return true;
    if (!ad)
        return false;
    if (auto cd = ad.isClassDeclaration())
        for (auto b = cd.baseClass; b; b = b.baseClass)
            if (p is b)
                return true;
    return false;
}

/// Whether field `v` may be accessed from `sc` (D's private and package
/// are per module; protected does not apply to struct fields)
bool fieldVisible(VarDeclaration v, Scope* sc)
{
    return symVisible(v, sc);
}

/// Whether `d` is public, or private or package in the module of `sc`
bool symVisible(Declaration v, Scope* sc)
{
    const k = v.visibility.kind;
    if (k == Visibility.Kind.public_)
        return true;
    if (k == Visibility.Kind.private_)
        return v.getAccessModule() is sc._module;
    if (k == Visibility.Kind.package_)
    {
        import dmd.access : checkSymbolAccess;
        return checkSymbolAccess(sc, v);
    }
    return false;
}

/// Why okField turns `v` down (stats only)
const(char)* fieldWhy(VarDeclaration v, AggregateDeclaration sd, Scope* sc)
{
    if (!v.isField() || !fieldOf(v, sd)) return "not a field of it";
    if (v.isBitFieldDeclaration()) return "bit field";
    if (!v.type || v.errors || v.semanticRun < PASS.semanticdone) return "not analysed";
    if (v.storage_class & (STC.deprecated_ | STC.disable | STC.system | STC.static_ | STC.manifest | STC.ref_))
        return "field storage class";
    if (v.userAttribDecl) return "field attributes";
    if (sc && !fieldVisible(v, sc)) return v.visibility.kind == Visibility.Kind.private_ ? (sc._module ? "private field, other module" : "private field, no module") : v.visibility.kind == Visibility.Kind.package_ ? "package field" : "protected/export field";
    return "field type";
}

/// `e1.v` for a field `v`.
Expression dotVar(Loc loc, Expression e1, VarDeclaration v)
{
    auto dve = new DotVarExp(loc, e1, v);
    dve.type = v.type.addMod(e1.type.mod);
    return dve;
}

/// A field named by an identifier in a member function: `this.v`.
Expression fieldExp(IdentifierExp ie, VarDeclaration v, Scope* sc)
{
    auto te = thisExp(ie.loc, sc);
    if (!te || !okField(v, plainAgg(te.type), sc))
        return null;
    return dotVar(ie.loc, te, v);
}

Expression varExp(IdentifierExp ie, Scope* sc)
{
    lastField = null;
    auto v = localVar(ie, sc);
    if (!v && lastField)
    {
        if (auto r = fieldExp(ie, lastField, sc))
            return r;
    }
    if (!v)
    {
        const(char)* kind;
        return fail(ie, stats ? identWhy(ie, sc, kind) : null, kind);
    }
    if (v.type.mod && expandable(v))
        needOptimize = true;    // `optimize` may replace it by its value
    auto ve = new VarExp(ie.loc, v);
    ve.type = v.type;
    return ve;
}

/// A type the fast path takes as is: a scalar basic type, or an alias of
/// one written as a plain identifier (`size_t`). Returns the type after
/// type semantic, or null.
Type scalarType(Type t, Scope* sc)
{
    if (t.deco)
        return localType(t) ? t : null;
    auto ti = t.isTypeIdentifier();
    if (!ti || ti.idents.length || ti.mod)
        return null;
    Dsymbol scopesym;
    Dsymbol s = sc.search(ti.loc, ti.ident, scopesym);
    if (!s || s.errors || scopesym.isWithScopeSymbol())
        return null;
    auto ad = s.isAliasDeclaration();
    if (!ad || ad.semanticRun < PASS.semanticdone || ad.aliassym || !ad.type || !ad.type.deco ||
        ad.isDeprecated() || (ad.storage_class & STC.disable) || ad.userAttribDecl ||
        ad.visibility.kind != Visibility.Kind.public_)
        return null;
    return localType(ad.type) ? ad.type : null;
}

/// The type both operands of arithmetic on `t1` and `t2` are converted to
/// (the usual arithmetic conversions), or null if the fast path does not do it.
Type arithMerge(Type t1, Type t2)
{
    if (t1 is t2)   // no conversion, qualifiers kept
    {
        auto u = unqual(t1);
        return u && arithType(u) ? t1 : null;
    }
    t1 = unqual(t1);
    t2 = unqual(t2);
    if (!t1 || !t2)
        return null;
    if (t1 is t2)
        return arithType(t1) ? t1 : null;
    if (!arithType(t1) || !arithType(t2))
        return null;
    const i1 = integralType(t1), i2 = integralType(t2);
    if (i1 && i2)
    {
        const big1 = t1 is Type.tint64 || t1 is Type.tuns64;
        const big2 = t2 is Type.tint64 || t2 is Type.tuns64;
        if (big1 != big2)
            return big1 ? t1 : t2;
        // same size, one of them unsigned
        return (t1 is Type.tuns32 || t1 is Type.tuns64) ? t1 : t2;
    }
    if (i1)
        return t2;
    if (i2)
        return t1;
    return Type.tfloat64;   // float and double
}

/// `e` converted to `t` as the usual arithmetic conversions do.
Expression convert(Expression e, Type t, Scope* sc)
{
    import dmd.dcast : castTo;
    if (e.type is t)
        return e;
    if (auto ie = e.isIntegerExp())
    {
        // VRP may narrow negative literals differently; keep to the plain cases
        if (cast(long)ie.getInteger() < 0)
            return null;
    }
    return foldConv(e.castTo(sc, t));
}

/* A conversion of `e` needs optimize() only if it holds a literal (const
 * variables already ask for it when they are read)
 */
/// Whether optimize() may replace a read of the qualified variable `v` by
/// its value (expandVar)
bool expandable(VarDeclaration v)
{
    if (v.storage_class & STC.manifest || !v._init)
        return true;
    import dmd.init : ExpInitializer;
    auto ei = v._init.isExpInitializer();
    if (!ei || !ei.exp)
        return true;
    auto ae = ei.exp.isConstructExp();
    if (!ae || !ae.e2.type)
        return true;
    return ae.e2.isConst() != 0 || ae.e2.op == EXP.string_;
}

/// A leaf optimize() handles by itself
private bool leaf(Expression e)
{
    switch (e.op)
    {
    case EXP.int64, EXP.float64, EXP.variable:
        return true;
    case EXP.dotVariable:
    {
        auto e1 = e.isDotVarExp().e1;
        return e1.op == EXP.this_ || e1.op == EXP.variable;
    }
    default:
        return false;
    }
}

Expression foldConv(Expression e)
{
    // a converted literal folds by itself, as optimize() would fold it
    // (and a cast of a variable to its unqualified type is painted)
    if (auto ce = e.isCastExp())
    {
        if (leaf(ce.e1))
        {
            const lit = ce.e1.op == EXP.int64 || ce.e1.op == EXP.float64;
            auto r = ce.optimize(WANTvalue);
            if (!lit && (r.op == EXP.int64 || r.op == EXP.float64))
                needOptimize = true;    // a constant now: its parents may fold
            return r;
        }
    }
    noteConv(e);
    return e;
}

void noteConv(Expression e)
{
    if (!needOptimize && hasLiteral(e))
        needOptimize = true;
}

bool hasLiteral(Expression e)
{
    if (e.type && e.type.mod)
        return true;    // optimize() paints casts of qualified values
    switch (e.op)
    {
    case EXP.int64, EXP.float64:
        return true;
    case EXP.variable, EXP.this_:
        return false;
    case EXP.question:
    {
        auto ce = e.isCondExp();
        return hasLiteral(ce.econd) || hasLiteral(ce.e1) || hasLiteral(ce.e2);
    }
    case EXP.call:
        return true;    // (arguments; rare)
    default:
        if (auto be = e.isBinExp())
            return hasLiteral(be.e1) || hasLiteral(be.e2);
        if (auto ue = e.isUnaExp())
            return hasLiteral(ue.e1);
        return true;
    }
}

/// `e1[e2]` for a slice of scalars; reuses `ie` if given.
Expression index(Loc loc, Expression e1, Expression e2, bool modifiable, IndexExp ie, Scope* sc)
{
    e1 = fexp(e1, sc);
    if (!e1)
        return null;
    const tya = e1.type.ty;
    if (tya != Tarray && tya != Tsarray || !readType(e1.type.nextOf()) ||
        e1.op != EXP.variable && e1.op != EXP.dotVariable)
        return fail(e1, "indexed", stats ? typeKind(e1.type) : null);
    e2 = fexp(e2, sc);
    if (!e2)
        return null;
    auto t2 = unqual(e2.type);
    if (!t2 || !integralType(t2) && !smallIntegral(t2))
        return null;
    if (e2.type !is Type.tsize_t)
    {
        if (t2 is Type.tint64)
            return null;
        if (auto lit = e2.isIntegerExp())
            if (cast(long)lit.getInteger() < 0)
                return null;
        import dmd.dcast : implicitCastTo;
        e2 = e2.implicitCastTo(sc, Type.tsize_t);
        e2 = foldConv(e2);
    }
    if (!ie)
        ie = new IndexExp(loc, e1, e2);
    else
    {
        ie.e1 = e1;
        ie.e2 = e2;
    }
    ie.modifiable = modifiable;
    ie.type = e1.type.nextOf();
    if (auto tsa = e1.type.isTypeSArray())
    {
        // as IndexExp semantic: the index is folded, and proven in bounds if it can be
        import dmd.intrange : IntRange, SignExtendedNumber;
        import dmd.dcast : getIntRange;
        import dmd.expressionsem : toInteger;
        const length = tsa.dim.toInteger();
        if (!length)
            return null;
        ie.e2 = ie.e2.optimize(WANTvalue);
        if (auto lit = ie.e2.isIntegerExp())
            if (lit.getInteger() >= length)
                return null;    // (optimize() reports it)
        auto bounds = IntRange(SignExtendedNumber(0), SignExtendedNumber(length - 1));
        ie.indexIsInBounds |= bounds.contains(getIntRange(ie.e2));
    }
    return ie;
}

bool smallIntegral(Type t) { return isKind(t, kSmall); }

/// `f(args)` of a free function, or `e.f(args)` of a member function of a
/// plain struct, with scalar (or `ref` struct) parameters and a scalar result.
Expression call(CallExp ce, Scope* sc)
{
    import dmd.expressionsem : fastCallCommit;
    if (ce.rvalue || ce.isUfcsRewrite || ce.directcall || ce.f)
        return fail(ce, "pre-resolved");
    if (ce.names)
    {
        foreach (ref nm; *ce.names)
            if (nm.name)
                return fail(ce, "named arguments");
    }
    FuncDeclaration f;
    Expression ethis;
    Loc e1loc = ce.e1.loc;
    Loc dotloc = ce.e1.loc;
    if (auto ie = ce.e1.isIdentifierExp())
    {
        if (ie.rvalue)
            return fail(ce, "rvalue");
        Dsymbol scopesym;
        Dsymbol s = sc.search(ie.loc, ie.ident, scopesym);
        cache = SearchCache(ie, sc, s, scopesym, symtabEpoch);
        if (!s || s.errors || scopesym.isWithScopeSymbol())
            return fail(ce, "callee not found/with");
        if (auto ad = s.isAliasDeclaration())
        {
            // `alias g = f;` or a selective import of f: symbolToExp checks the alias then
            // takes f
            if (!ad.aliassym || ad.semanticRun < PASS.semanticdone || ad.errors || ad.isDeprecated() ||
                (ad.storage_class & (STC.disable | STC.templateparameter)) || ad.userAttribDecl ||
                !ad.aliassym.isFuncDeclaration() || ad.aliassym.isFuncAliasDeclaration())
                return fail(ce, "alias");
            s = ad.aliassym;
        }
        f = s.isFuncDeclaration();
        if (f && f.needThis() && !f.isNested())
        {
            // `f(args)` of a member function in a member function: `this.f(args)`
            // (CallExp semantic supplies `this` at the call's location)
            auto te = thisExp(ce.loc, sc);
            auto sd = te ? plainStruct(te.type) : null;
            if (!sd || sd.isNested())
                return fail(ce, "method with implicit this");
            if (auto why = methodWhy(f, te, sd, sc))
                return fail(ce, why);
            ethis = te;
            dotloc = ce.loc;
        }
        else if (!f || f.needThis() || f.isNested())
            return fail(ce, stats ? calleeWhy(s) : null);
    }
    else if (auto die = ce.e1.isDotIdExp())
    {
        if (die.arrow || die.wantsym || die.noderef || die.rvalue)
            return fail(ce, "dotid flags");
        auto e1 = fexp(die.e1, sc);
        if (!e1)
            return null;
        if (e1.op != EXP.variable && e1.op != EXP.this_ && e1.op != EXP.dotVariable)
            return fail(ce, "receiver shape", EXPtoString(e1.op).ptr);
        auto sd = plainStruct(e1.type);
        if (!sd || sd.isNested())
            return fail(ce, "receiver", stats ? typeKind(e1.type) : null);
        auto s = sd.search(die.loc, die.ident);
        f = s ? s.isFuncDeclaration() : null;
        if (!f || f.toParent() !is sd || !f.needThis() || f.isNested())
            return fail(ce, !s ? "method not found (ufcs/alias this)" : !s.isFuncDeclaration() ? "member not function" : s.isFuncDeclaration().toParent() !is sd ? "inherited/mixin method" : "static/nested method");
        if (auto why = methodWhy(f, e1, sd, sc))
            return fail(ce, why);
        ethis = e1;
    }
    else
        return fail(ce, "callee shape", EXPtoString(ce.e1.op).ptr);
    if (f.overnext || f.isFuncAliasDeclaration() || f.isFuncLiteralDeclaration() || f.errors || f.interfaceVirtual)
        return fail(ce, f.overnext ? "overloaded" : f.isFuncLiteralDeclaration() ? "function literal" : "callee alias/errors");
    if (f.semanticRun < PASS.semanticdone || !f.originalType || f.inferRetType || f.deferred3 ||
        (f.storage_class & (STC.inference | STC.deprecated_ | STC.disable | STC.templateparameter)) ||
        f._scope && f._scope.deferSemantic3InCompilerHook)
        return fail(ce, "callee not analysed/inferred");
    if (f.isInstantiated() || f.hasDualContext || f.userAttribDecl ||
        !symVisible(f, sc) || f.isCtorDeclaration() || f.tintro || f.isVirtual())
        return fail(ce, f.isInstantiated() ? "template function" : f.isVirtual() ? "virtual" : !symVisible(f, sc) ? "non-public callee" : f.userAttribDecl ? "callee UDA" : "callee other");
    auto tf = f.type.isTypeFunction();
    if (!tf || !tf.deco || !tf.next || tf.isRef || tf.isRvalue || tf.parameterList.varargs != VarArg.none ||
        tf.isWild() || tf.isScopeQual || tf.isReturn || tf.isReturnScope)
        return fail(ce, "signature (ref/varargs/scope)");
    auto tret = unqual(tf.next);
    if (tf.next.ty != Tvoid && !(tret && localType(tret)))
        return fail(ce, "return type", stats ? typeKind(tf.next) : null);
    const n = ce.arguments ? ce.arguments.length : 0;
    auto params = tf.parameterList.parameters;
    if ((params ? params.length : 0) != n)
        return fail(ce, "argument count (defaults)");
    // the caller's attributes must hold for the callee (else errors or inference)
    auto caller = sc.func;
    if (caller.purityInprocess || caller.safetyInprocess || caller.nothrowInprocess || caller.nogcInprocess)
        return fail(ce, "caller inferring attributes");
    auto ctf = caller.type.isTypeFunction();
    if (!ctf || ctf.purity && !tf.purity || ctf.isNothrow && !tf.isNothrow ||
        ctf.isNogc && !tf.isNogc || ctf.trust >= TRUST.safe && tf.trust < TRUST.trusted)
        return fail(ce, "attribute mismatch");
    if (sc.debug_ || sc.ctfe || sc.ctfeBlock || sc.traitsCompiles || sc.deferSemantic3InCompilerHook)
        return fail(ce, "debug/ctfe scope");

    foreach (i; 0 .. n)
    {
        auto p = (*params)[i];
        if (p.storageClass & (STC.out_ | STC.lazy_ | STC.return_ | STC.scope_ | STC.auto_ |
                              STC.autoref | STC.variadic | STC.alias_ | STC.manifest | STC.constscoperef) ||
            p.userAttribDecl)
            return fail(ce, "parameter storage class");
        if (p.storageClass & STC.ref_)
        {
            if (!plainStruct(p.type))
                return fail(ce, "ref parameter type");
        }
        else
        {
            auto pt = unqual(p.type);
            if (!pt || !localType(pt))
                return fail(ce, "parameter type", stats ? typeKind(p.type) : null);
        }
    }
    // type the arguments; they are stored only once all are typed
    Expression[8] buf;
    if (n > buf.length)
        return fail(ce, "many arguments");
    foreach (i; 0 .. n)
    {
        auto arg = fexp((*ce.arguments)[i], sc);
        if (!arg)
            return null;
        auto p = (*params)[i];
        auto pt = p.type;
        if (p.storageClass & STC.ref_)
        {
            // an lvalue struct of the parameter's type (const may be added)
            if (arg.op != EXP.variable && arg.op != EXP.dotVariable && arg.op != EXP.this_)
                return fail(ce, "ref argument shape");
            if (!arg.type.equals(pt) &&
                !(pt.mod == MODFlags.const_ && arg.type.mod != MODFlags.shared_ && plainStruct(arg.type) is plainStruct(pt)))
                return fail(ce, "ref argument type");
            if (auto ve = arg.isVarExp())
                if (ve.var.storage_class & STC.temp)
                    return fail(ce, "temporary ref argument");
        }
        else if (arg.type !is pt)
        {
            auto u = unqual(pt);
            if (arithMerge(u, arg.type) !is u || unqual(arg.type) is Type.tfloat64 && u !is Type.tfloat64)
                return fail(ce, "argument conversion");
            if (auto lit = arg.isIntegerExp())
                if (cast(long)lit.getInteger() < 0)
                    return fail(ce, "negative literal");
            noteConv(arg);     // functionParameters converts it
        }
        buf[i] = arg;
    }
    foreach (i; 0 .. n)
        (*ce.arguments)[i] = buf[i];
    callsTyped++;
    auto r = fastCallCommit(ce, e1loc, f, ethis, dotloc, sc);
    if (!r)
        return null;    // (errors reported, generic path reports them again)
    if (r !is ce)
        needOptimize = true;
    return r;
}

/// Why the fast path does not call method `f` of `sd` on `e1`, or null
const(char)* methodWhy(FuncDeclaration f, Expression e1, StructDeclaration sd, Scope* sc)
{
    if (f.toParent() !is sd || !f.needThis() || f.isNested())
        return "inherited/mixin/static method";
    // the method's `this` qualifier must take e1's
    const fmod = f.type.mod;
    const emod = e1.type.mod;
    if (!(fmod == emod || fmod == MODFlags.const_ && (emod == 0 || emod == MODFlags.immutable_)))
        return "this qualifier";
    if (f.isCtorDeclaration() || f.isDtorDeclaration() || f.isPostBlitDeclaration() ||
        f.isInvariantDeclaration() || f.isStatic())
        return "special member";
    if (sc.func.isInvariantDeclaration())
        return "in invariant";
    return null;
}

/// Why the callee symbol is not a plain function (stats only)
const(char)* calleeWhy(Dsymbol s)
{
    if (auto f = s.isFuncDeclaration())
        return f.isNested() ? "nested function" : "method with implicit this";
    if (s.isTemplateDeclaration()) return "template";
    if (s.isOverloadSet()) return "overload set";
    if (s.isAggregateDeclaration()) return "type (constructor/literal)";
    if (s.isVarDeclaration()) return "variable (delegate/function pointer)";
    if (s.isAliasDeclaration()) return "alias";
    if (s.isImport() || s.isModule()) return "module";
    return "other symbol";
}

/// Whether `e` is a local the fast path may assign to.
Expression lvalue(Expression e, Scope* sc)
{
    if (auto ve = e.isVarExp())
    {
        auto v = ve.var.isVarDeclaration();
        if (!okVar(v, sc) || !localType(v.type) || (v.storage_class & (STC.const_ | STC.immutable_)) ||
            ve.type && ve.type !is v.type)
            return null;
        ve.type = v.type;
        return ve;
    }
    if (auto ae = e.isArrayExp())
    {
        // element of a slice of mutable scalars (not in constructors, where the
        // first assignment to an element of a field's static array constructs it)
        if (!ae.arguments || ae.arguments.length != 1 || (*ae.arguments)[0].op == EXP.interval ||
            sc.func.isCtorDeclaration() || sc.func.isPostBlitDeclaration() || sc.func.isDtorDeclaration())
            return null;
        auto r = index(ae.loc, ae.e1, (*ae.arguments)[0], true, null, sc);
        if (!r || r.type.mod || !localType(r.type))
            return null;
        return r;
    }
    auto ie = e.isIdentifierExp();
    if (!ie || ie.parens)
        return null;
    lastField = null;
    auto v = localVar(ie, sc);
    if (!v && lastField)
    {
        // a field of `this` outside constructors
        if (sc.func.isCtorDeclaration() || sc.func.isPostBlitDeclaration() || sc.func.isDtorDeclaration() ||
            !localType(lastField.type))
            return null;
        auto r = fieldExp(ie, lastField, sc);
        if (!r || r.isDotVarExp().e1.type.mod)
            return null;
        return r;
    }
    if (!v || !localType(v.type) || (v.storage_class & (STC.const_ | STC.immutable_)))
        return null;
    auto ve = new VarExp(ie.loc, v);
    ve.type = v.type;
    return ve;
}

bool isLiteral(Expression e)
{
    return e.op == EXP.int64 || e.op == EXP.float64;
}

/// Checks on a literal right operand: false if the generic path reports
/// an error for it (division by zero, shift count out of range).
bool literalOk(EXP op, Expression e2, Type t)
{
    auto ie = e2.isIntegerExp();
    if (!ie)
        return true;
    t = unqual(t);
    switch (op)
    {
    case EXP.div, EXP.mod, EXP.divAssign, EXP.modAssign:
        return !integralType(t) || ie.getInteger() != 0;
    case EXP.leftShift, EXP.rightShift, EXP.unsignedRightShift,
         EXP.leftShiftAssign, EXP.rightShiftAssign, EXP.unsignedRightShiftAssign:
        return ie.getInteger() < ((t is Type.tint32 || t is Type.tuns32) ? 32 : 64);
    default:
        return true;
    }
}

/// Type `e`, or return null and mark it so that the generic path, which types its
/// operands through expressionSemantic, does not try the fast path on it again
Expression fexp(Expression e, Scope* sc)
{
    auto r = fexpImpl(e, sc);
    if (!r)
        e.fastFailed = true;
    return r;
}

private Expression fexpImpl(Expression e, Scope* sc)
{
    switch (e.op)
    {
    case EXP.int64:
        if (!e.type || !integralType(e.type) && e.type !is Type.tbool)
            return null;
        return e;

    case EXP.float64:
        if (e.type !is Type.tfloat64 && e.type !is Type.tfloat32)
            return null;
        return e;

    case EXP.identifier:
        return varExp(e.isIdentifierExp(), sc);

    case EXP.variable:
    {
        auto ve = e.isVarExp();
        auto v = ve.var.isVarDeclaration();
        if (!okVar(v, sc) || ve.type && ve.type !is v.type)
            return fail(e, stats ? (okVar(v, sc) ? "type changed" : varWhy(v, sc)) : null,
                stats && v ? typeKind(v.type) : null);
        if (v.type.mod && expandable(v))
            needOptimize = true;
        ve.type = v.type;
        return ve;
    }

    case EXP.cast_:
    {
        import dmd.dcast : castTo;
        auto ce = e.isCastExp();
        if (!ce.to || ce.mod != cast(ubyte)~0 || ce.e1.op == EXP.address || ce.e1.op == EXP.star ||
            ce.e1.op == EXP.negate || ce.e1.op == EXP.uadd)
            return fail(e);
        Type to = scalarType(ce.to, sc);
        if (!to)
            return fail(e);
        auto e1 = fexp(ce.e1, sc);
        if (!e1 || !unqual(e1.type) || !scalarType2(unqual(e1.type)))
            return null;
        if (unqual(e1.type) is to && e1.type !is to)
            return fail(e);     // qualifier-only cast
        if (isLiteral(e1) || e1.type.mod)
            needOptimize = true;
        ce.to = to;
        ce.e1 = e1;
        auto r = e1.castTo(sc, to);
        if (!r.isCastExp() && r !is e1)
            needOptimize = true;    // e.g. pushed into the branches of ?:
        return r;
    }

    case EXP.add, EXP.min, EXP.mul, EXP.div, EXP.mod:
    case EXP.and, EXP.or, EXP.xor:
    case EXP.lessThan, EXP.lessOrEqual, EXP.greaterThan, EXP.greaterOrEqual:
    case EXP.equal, EXP.notEqual:
    {
        auto be = cast(BinExp)e;
        auto e1 = fexp(be.e1, sc);
        if (!e1)
            return null;
        auto e2 = fexp(be.e2, sc);
        if (!e2)
            return null;
        auto u1 = unqual(e1.type), u2 = unqual(e2.type);
        if (!u1 || !u2 || !scalarType2(u1) || !scalarType2(u2))
            return null;
        const bitop = e.op == EXP.and || e.op == EXP.or || e.op == EXP.xor;
        const cmp = e.op == EXP.lessThan || e.op == EXP.lessOrEqual || e.op == EXP.greaterThan ||
                    e.op == EXP.greaterOrEqual || e.op == EXP.equal || e.op == EXP.notEqual;
        const eq = e.op == EXP.equal || e.op == EXP.notEqual;
        if ((u1 is Type.tbool || u2 is Type.tbool) && !eq)
            return null;
        if (isLiteral(e1) && isLiteral(e2))
            return null;    // constant folding
        Type t;
        if (e1.type is e2.type && !e1.type.mod && arithType(u1))
            t = e1.type;    // typeMerge: no conversions
        else
        {
            // the usual arithmetic conversions, as the generic path does them
            import dmd.dcast : typeMerge;
            Expression x1 = e1, x2 = e2;
            t = typeMerge(sc, e.op, x1, x2);
            if (!t || x1.op == EXP.error || x2.op == EXP.error)
                return null;    // (no errors: all operands are scalars)
            e1 = x1;
            e2 = x2;
            e1 = foldConv(e1);
            e2 = foldConv(e2);
        }
        auto ut = unqual(t);
        if (!ut || !localType(ut) || bitop && !integralType(ut))
            return null;
        if (!literalOk(e.op, e2, ut))
            return null;
        be.e1 = e1;
        be.e2 = e2;
        be.type = cmp ? Type.tbool : t;
        return be;
    }

    case EXP.leftShift, EXP.rightShift, EXP.unsignedRightShift:
    {
        auto be = cast(BinExp)e;
        auto e1 = fexp(be.e1, sc);
        if (!e1)
            return null;
        auto e2 = fexp(be.e2, sc);
        if (!e2)
            return null;
        Type t1 = unqual(e1.type);
        if (!t1 || !integralType(t1) || unqual(e2.type) !is Type.tint32 || isLiteral(e1))
            return null;
        if (!literalOk(e.op, e2, t1))
            return null;
        if (e2.type !is Type.tint32)
        {
            import dmd.dcast : castTo;
            e2 = e2.castTo(sc, Type.tint32);
            e2 = foldConv(e2);
        }
        be.e1 = e1;
        be.e2 = e2;
        be.type = e1.type;
        return be;
    }

    case EXP.andAnd, EXP.orOr:
    {
        auto be = cast(BinExp)e;
        auto e1 = fexp(be.e1, sc);
        if (!e1 || e1.type !is Type.tbool || isLiteral(e1))
            return null;
        auto e2 = fexp(be.e2, sc);
        if (!e2 || e2.type !is Type.tbool || isLiteral(e2))
            return null;
        be.e1 = e1;
        be.e2 = e2;
        be.type = Type.tbool;
        return be;
    }

    case EXP.not:
    {
        auto ue = cast(UnaExp)e;
        auto e1 = fexp(ue.e1, sc);
        if (!e1 || e1.type !is Type.tbool || isLiteral(e1))
            return null;
        ue.e1 = e1;
        ue.type = Type.tbool;
        return ue;
    }

    case EXP.negate, EXP.tilde:
    {
        auto ue = cast(UnaExp)e;
        auto e1 = fexp(ue.e1, sc);
        if (!e1 || isLiteral(e1) || !arithType(e1.type))
            return null;
        if (e.op == EXP.tilde && !integralType(e1.type))
            return null;
        ue.e1 = e1;
        ue.type = e1.type;
        return ue;
    }

    case EXP.assign:
    {
        auto ae = cast(AssignExp)e;
        if (ae.memset != MemorySet.none)
            return null;
        auto e1 = lvalue(ae.e1, sc);
        if (!e1)
            return null;
        auto e2 = fexp(ae.e2, sc);
        if (!e2 || e2.type !is e1.type)
            return null;
        ae.e1 = e1;
        ae.e2 = e2;
        ae.type = e1.type;
        return ae;
    }

    case EXP.addAssign, EXP.minAssign, EXP.mulAssign, EXP.divAssign, EXP.modAssign,
         EXP.andAssign, EXP.orAssign, EXP.xorAssign:
    {
        auto be = cast(BinExp)e;
        auto e1 = lvalue(be.e1, sc);
        if (!e1 || !arithType(e1.type))
            return null;
        auto e2 = fexp(be.e2, sc);
        if (!e2)
            return null;
        if (arithMerge(e1.type, e2.type) !is e1.type)
            return null;
        if (e.op == EXP.andAssign || e.op == EXP.orAssign || e.op == EXP.xorAssign)
        {
            if (!integralType(e1.type) || !integralType(e2.type))
                return null;
        }
        if (!literalOk(e.op, e2, e1.type))
            return null;
        e2 = convert(e2, e1.type, sc);
        if (!e2)
            return null;
        be.e1 = e1;
        be.e2 = e2;
        be.type = e1.type;
        return be;
    }

    case EXP.leftShiftAssign, EXP.rightShiftAssign, EXP.unsignedRightShiftAssign:
    {
        auto be = cast(BinExp)e;
        auto e1 = lvalue(be.e1, sc);
        if (!e1 || e1.type !is Type.tint32)   // else the shift count gets two casts
            return null;
        auto e2 = fexp(be.e2, sc);
        if (!e2 || e2.type !is Type.tint32 || !literalOk(e.op, e2, e1.type))
            return null;
        be.e1 = e1;
        be.e2 = e2;
        be.type = e1.type;
        return be;
    }

    case EXP.plusPlus, EXP.minusMinus:
    {
        auto pe = cast(PostExp)e;
        auto e1 = lvalue(pe.e1, sc);
        if (!e1 || e1.type !is Type.tint32 || pe.e2.type !is Type.tint32)
            return null;
        Expression e2 = pe.e2;
        if (e1.type !is Type.tint32)
        {
            import dmd.dcast : castTo;
            e2 = e2.castTo(sc, e1.type);
            e2 = foldConv(e2);
        }
        pe.e1 = e1;
        pe.e2 = e2;
        pe.type = e1.type;
        return pe;
    }

    case EXP.prePlusPlus, EXP.preMinusMinus:
    {
        // the generic path rewrites ++e1 as e1 += 1
        auto pe = cast(PreExp)e;
        auto e1 = lvalue(pe.e1, sc);
        if (!e1 || e1.type !is Type.tint32)
            return null;
        Expression e2 = IntegerExp.literal!1;
        if (e1.type !is Type.tint32)
        {
            import dmd.dcast : castTo;
            e2 = e2.castTo(sc, e1.type);
            e2 = foldConv(e2);
        }
        BinExp r = e.op == EXP.prePlusPlus ? new AddAssignExp(e.loc, e1, e2) : new MinAssignExp(e.loc, e1, e2);
        r.type = e1.type;
        return r;
    }

    case EXP.declaration:
        return declaration(e.isDeclarationExp(), sc);

    case EXP.dotVariable:
    {
        auto dve = e.isDotVarExp();
        auto v = dve.var.isVarDeclaration();
        if (!v)
            return fail(e, "not a variable");
        auto e1 = fexp(dve.e1, sc);
        if (!e1)
            return null;
        auto sd = plainAgg(e1.type);
        if (!sd)
            return fail(e, "receiver", stats ? typeKind(e1.type) : null);
        // (a resolved DotVarExp gets no access check: the generic path or the
        // compiler built it)
        if (!okField(v, sd, null))
            return fail(e, stats ? fieldWhy(v, sd, null) : null, stats ? typeKind(v.type) : null);
        dve.e1 = e1;
        dve.type = v.type.addMod(e1.type.mod);
        return dve;
    }

    case EXP.array:
    {
        auto ae = e.isArrayExp();
        if (!ae.arguments || ae.arguments.length != 1 || (*ae.arguments)[0].op == EXP.interval)
            return fail(e);
        return index(ae.loc, ae.e1, (*ae.arguments)[0], ae.modifiable, null, sc);
    }

    case EXP.index:
    {
        auto ie = e.isIndexExp();
        if (ie.lengthVar || ie.indexIsInBounds)
            return fail(e);
        return index(ie.loc, ie.e1, ie.e2, ie.modifiable, ie, sc);
    }

    case EXP.call:
        return call(e.isCallExp(), sc);

    case EXP.this_:
    {
        auto te = thisExp(e.loc, sc);
        if (!te)
        {
            const(char)* w;
            if (stats)
            {
                auto fd = sc.func;
                auto ad = fd.isMemberLocal();
                w = !fd.vthis ? "no this" : fd.isNested() ? "nested" :
                    ad && ad.isClassDeclaration() ? "class" : ad && ad.isStructDeclaration() ? "struct not plain" : "other";
            }
            return fail(e, w);
        }
        return te;
    }

    case EXP.dotIdentifier:
    {
        import dmd.id : Id;
        import dmd.dsymbolsem : search;
        auto die = e.isDotIdExp();
        if (die.arrow || die.wantsym || die.noderef || die.rvalue)
            return fail(e);
        auto e1 = fexp(die.e1, sc);
        if (!e1)
            return null;
        if (e1.type.ty == Tarray && die.ident == Id.length)
        {
            auto le = new ArrayLengthExp(die.loc, e1);
            le.type = Type.tsize_t;
            return le;
        }
        if (e1.type.ty == Tsarray && die.ident == Id.length &&
            (e1.op == EXP.variable || e1.op == EXP.dotVariable || e1.op == EXP.this_))
        {
            import dmd.expressionsem : toInteger;
            needOptimize = true;    // (as the generic path, which gives the dimension)
            return new IntegerExp(die.loc, e1.type.isTypeSArray().dim.toInteger(), Type.tsize_t);
        }
        if (auto tp = e1.type.isTypePointer())
        {
            // `p.v` is `(*p).v`
            if (!plainStruct(tp.next) || tp.next.mod & (MODFlags.shared_ | MODFlags.wild))
                return fail(e, "receiver", "pointer");
            auto pe = new PtrExp(die.loc, e1);
            pe.type = tp.next;
            e1 = pe;
        }
        auto sd = plainAgg(e1.type);
        if (!sd)
            return fail(e, "receiver", stats ? typeKind(e1.type) : null);
        auto s = sd.search(die.loc, die.ident);
        auto v = s ? s.isVarDeclaration() : null;
        if (!v)
            return fail(e, !s ? "not found (ufcs/alias this)" : s.isFuncDeclaration() || s.isOverloadSet() ?
                "member function (property)" : "member not variable");
        if (!okField(v, sd, sc))
            return fail(e, stats ? fieldWhy(v, sd, sc) : null, stats ? typeKind(v.type) : null);
        return dotVar(die.loc, e1, v);
    }

    case EXP.question:
    {
        auto ce = e.isCondExp();
        auto ec = fexp(ce.econd, sc);
        if (!ec || isLiteral(ec) || !localType(unqual(ec.type)))
            return null;
        auto e1 = fexp(ce.e1, sc);
        if (!e1)
            return null;
        auto e2 = fexp(ce.e2, sc);
        if (!e2)
            return null;
        Type t;
        if (e1.type is e2.type)
        {
            if (!localType(unqual(e1.type)))
                return null;
            t = e1.type;
        }
        else
        {
            t = arithMerge(e1.type, e2.type);
            if (!t)
                return null;
            e1 = convert(e1, t, sc);
            if (!e1)
                return null;
            e2 = convert(e2, t, sc);
            if (!e2)
                return null;
        }
        ce.econd = ec;
        ce.e1 = e1;
        ce.e2 = e2;
        ce.type = t;
        return ce;
    }

    default:
        return fail(e);
    }
}

/***************************************
 * `T v = init;` of a local scalar: what DeclarationExp semantic and
 * VarDeclaration semantic come to for it.
 */
Expression declaration(DeclarationExp de, Scope* sc)
{
    import dmd.dsymbolsem : insert;
    import dsem = dmd.dsymbolsem;
    import dmd.globals : global;
    import dmd.init : ExpInitializer;
    import tsem = dmd.typesem;

    __gshared void* varVtbl;
    if (!varVtbl)
        varVtbl = *cast(void**) cast(void*) new VarDeclaration(Loc.initial, null, Id.This, null);
    auto v = de.declaration.isVarDeclaration();
    if (!v || *cast(void**) cast(void*) v != varVtbl)
        return null;
    if (v.semanticRun != PASS.initial || v._scope || !v.ident || v.overlapped || v.aliasTuple)
        return why(0);
    const stc = v.storage_class;
    if (stc & ~(STC.temp | STC.foreach_ | STC.const_ | STC.auto_))
        return why(1);
    if (sc.stc != STC.none || sc.inunion || sc.userAttribDecl || sc.aligndecl || sc.func.fes)
        return why(2);
    Type declared;      // the written type after type semantic; null if inferred
    if (v.type)
    {
        if (stc & STC.auto_)
            return why(1);
        declared = scalarType(v.type, sc);
        if (!declared)
            return why(4);
    }
    else if (!(stc & (STC.auto_ | STC.const_)))
        return why(3);
    auto ei = v._init ? v._init.isExpInitializer() : null;
    if (!ei)
        return why(5);

    // `v` must go into the scope without conflict or shadowing (else the
    // generic path reports it)
    auto inner = sc.inner();
    if (!inner || !inner.scopesym)
        return null;
    if (inner.scopesym.symtab && inner.scopesym.symtab.lookup(v.ident))
        return why(6);
    for (Scope* scx = sc.enclosing; scx && scx.func == sc.func; scx = scx.enclosing)
    {
        if (!scx.scopesym || !scx.scopesym.symtab)
            continue;
        if (scx.scopesym.symtab.lookup(v.ident))
            return why(6);
    }

    auto orig = sc.func.localsymtab.lookup(v.ident);
    if (orig && orig.localNum == ushort.max)
        return null;

    // the initializer is typed before `v` is in scope
    auto e2 = fexp(ei.exp, sc);
    if (!e2)
        return null;
    Type t = declared;
    if (!t)
    {
        // inferred from the initializer (`const x = c;` of a const `c` too)
        if (e2.type.mod && !(stc & STC.const_ && e2.type.mod == MODFlags.const_))
            return why(3);
        t = unqual(e2.type);
        if (!scalarType2(t))
            return why(3);
    }
    Type vtype = (stc & STC.const_) ? t.constOf() : t;
    if (e2.type !is vtype)
    {
        if (arithMerge(t, e2.type) !is t || e2.type is Type.tfloat64 && t !is Type.tfloat64)
            return why(7);
        if (auto ie = e2.isIntegerExp())
        {
            if (cast(long)ie.getInteger() < 0)
                return why(7);
        }
        import dmd.dcast : implicitCastTo;
        e2 = e2.implicitCastTo(sc, vtype);
        e2 = foldConv(e2);
    }

    // VarDeclaration semantic
    if (!declared)
    {
        v.storage_class &= ~STC.auto_;
        v.originalType = t;     // syntaxCopy of a basic type is itself
    }
    else if (!v.originalType)
        v.originalType = v.type.syntaxCopy();
    v.type = vtype;
    v.sequenceNumber = global.varSequenceNumber++;
    v.maybeScope = true;
    v.userAttribDecl = sc.userAttribDecl;
    v.cppnamespace = sc.namespace;
    v._linkage = sc.linkage;
    v.visibility = sc.visibility;
    v.alignment = dsem.alignment(sc);
    v.parent = sc.parent;
    if (v.alignment.isDefault())
        v.alignment = tsem.alignment(v.type);

    auto ve = new VarExp(v.loc, v);
    ve.type = v.type;
    auto ce = new ConstructExp(v.loc, ve, e2);
    ce.type = v.type;
    ei.exp = needOptimize ? ce.optimize(WANTvalue) : ce;
    needOptimize = false;   // (folded here; optimize() and checkGC() do nothing more to it)
    v.semanticRun = PASS.semanticdone;
    if (sc.scopesym && !sc.scopesym.isAggregateDeclaration())
    {
        for (ScopeDsymbol sym = sc.scopesym; sym && v.endlinnum == 0;
             sym = sym.parent ? sym.parent.isScopeDsymbol() : null)
            v.endlinnum = sym.endlinnum;
    }

    // DeclarationExp semantic
    v.parent = sc.parent;
    sc.insert(v);
    if (!sc.func.localsymtab.insert(v))
    {
        v.localNum = cast(ushort)(orig.localNum + 1);
        sc.func.localsymtab.update(v);
    }
    v.semanticRun = PASS.semantic2done;
    de.type = Type.tvoid;
    return de;
}

/***************************************
 * VarDeclaration semantic for a by-value parameter of a basic arithmetic
 * type (semantic3 declares every parameter this way).
 * Returns: false if `v` needs the generic path.
 */
private struct SearchCache
{
    IdentifierExp ie;
    Scope* sc;
    Dsymbol s, scopesym;
    uint epoch;
}
private __gshared SearchCache cache;

/***************************************
 * `sc.search(ie.ident)` for the generic IdentifierExp semantic: the result
 * the fast path found for the same expression and scope if no symbol table
 * changed since.
 */
public Dsymbol searchIdent(IdentifierExp ie, Scope* sc, out Dsymbol scopesym)
{
    if (cache.ie is ie && cache.sc is sc && cache.epoch == symtabEpoch)
    {
        cache.ie = null;
        scopesym = cache.scopesym;
        return cache.s;
    }
    return sc.search(ie.loc, ie.ident, scopesym);
}

public bool fastParam(VarDeclaration v, Scope* sc)
{
    import dsem = dmd.dsymbolsem;
    import dmd.globals : global;
    import tsem = dmd.typesem;

    if (!fsemOn() || !sc || sc.inunion || sc.inCfile || v._scope || v._init || v.semanticRun != PASS.initial)
        return false;
    const stc = v.storage_class & ~STC.temp;
    if (stc != STC.parameter && stc != (STC.parameter | STC.ref_))
        return false;
    if ((sc.stc & ~(STC.synchronized_ | STC.override_ | STC.abstract_ | STC.final_)) != STC.none)
        return false;
    auto t = v.type;
    if (!t || !t.deco)
        return false;
    // a basic scalar, a slice of them, or (by ref) a plain struct
    static bool basic(Type t)
    {
        auto tb = t.isTypeBasic();
        import dmd.typesem : isIntegral, isReal;
        return tb && tb.ty != Tvoid && (tb.isIntegral() || tb.isReal() || tb.ty == Tbool);
    }
    if (t.mod & ~MODFlags.const_)
        return false;
    if (stc & STC.ref_)
    {
        if (!plainStruct(t))
            return false;
    }
    else if (!(basic(t) && !t.mod || t.isTypeDArray() && basic(t.isTypeDArray().next)))
        return false;

    VarDeclaration twin;
    if (check)
    {
        twin = new VarDeclaration(v.loc, v.type, v.ident, null);
        twin.storage_class = v.storage_class;
        twin.parent = v.parent;
        dsem.dsymbolSemantic(twin, sc);
    }

    v.sequenceNumber = global.varSequenceNumber++;
    v.maybeScope = true;
    if (t.mod)
        v.storage_class |= STC.const_;      // reflect the type
    v.userAttribDecl = sc.userAttribDecl;
    v.cppnamespace = sc.namespace;
    v._linkage = sc.linkage;
    v.visibility = sc.visibility;
    v.alignment = dsem.alignment(sc);
    if (!v.originalType)
        v.originalType = t;     // syntaxCopy of these types is the type itself
    if (v.alignment.isDefault())
        v.alignment = tsem.alignment(t);
    v.parent = sc.parent;
    v.isdataseg = 2;        // as isDataseg() caches it for a parameter
    v.semanticRun = PASS.semanticdone;
    if (sc.scopesym && !sc.scopesym.isAggregateDeclaration())
    {
        for (ScopeDsymbol sym = sc.scopesym; sym && v.endlinnum == 0;
             sym = sym.parent ? sym.parent.isScopeDsymbol() : null)
            v.endlinnum = sym.endlinnum;
    }

    if (twin)
    {
        import core.stdc.stdio : fprintf, stderr;
        const size = typeid(VarDeclaration).initializer.length;
        auto a = cast(ubyte*) cast(void*) v;
        auto b = cast(ubyte*) cast(void*) twin;
        const seq = cast(size_t)(cast(ubyte*)&v.sequenceNumber - a);
        __gshared bool shown;
        if (!shown)
        {
            shown = true;
            fprintf(stderr, "offsets: ident %d parent %d loc %d semanticRun %d type %d storage %d\n",
                cast(int)(cast(ubyte*)&v.ident - a), cast(int)(cast(ubyte*)&v.parent - a), cast(int)(cast(ubyte*)&v.loc - a),
                0, cast(int)(cast(ubyte*)&v.type - a), cast(int)(cast(ubyte*)&v.storage_class - a));
        }
        foreach (i; 0 .. size)
        {
            if (i >= seq && i < seq + v.sequenceNumber.sizeof)
                continue;
            if (a[i] != b[i])
            {
                fprintf(stderr, "FSEMCHECK %s: parameter `%s` differs at byte %d (%02x vs %02x)\n", v.loc.toChars(), v.toChars(), cast(int)i, a[i], b[i]);
            }
        }
    }
    return true;
}
