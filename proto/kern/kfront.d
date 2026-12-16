/// Front end experiment: lexer, declaration pass and a single-pass body compiler that types each expression
/// and emits SSA for the kernel as it parses. It covers the subset of D used by bench/gen.py.
/// The point is to measure what a flat, allocation-free front end costs per line, end to end.
module kfront;
import kir, kssa, kopt, kcg, krun;
import core.stdc.stdio, core.stdc.stdlib, core.stdc.string;
import ldc.intrinsics : llvm_readcyclecounter;

// ---------------------------------------------------------------- tokens

enum T : ubyte
{
    eof, ident, intlit, fltlit,
    kModule, kStruct, kInt, kUint, kLong, kUlong, kFloat, kDouble, kBool, kVoid, kUbyte, kByte, kShort, kUshort, kSizeT,
    kConst, kRef, kIf, kElse, kFor, kForeach, kWhile, kSwitch, kCase, kDefault, kBreak, kReturn, kCast, kTrue, kFalse,
    lparen, rparen, lbrace, rbrace, lbrack, rbrack, semi, comma, dot, dotdot, question, colon,
    assign, eq, ne, lt, le, gt, ge, shl, shr, plus, minus, star, slash, percent, amp, pipe, caret, bang, tilde, andand, oror,
    plusAssign, minusAssign, starAssign, slashAssign, percentAssign, ampAssign, pipeAssign, caretAssign, shlAssign, shrAssign,
    plusplus, minusminus,
}
immutable string[] keywords = ["module", "struct", "int", "uint", "long", "ulong", "float", "double", "bool", "void", "ubyte", "byte",
    "short", "ushort", "size_t", "const", "ref", "if", "else", "for", "foreach", "while", "switch", "case", "default", "break", "return",
    "cast", "true", "false"];

struct Tok { T k; uint v; }             // v: identifier id, literal index, or source offset
struct Lit { ulong bits; uint ty; }
struct Ident { uint off; uint len; uint stampMod; uint decl; uint stampFn; uint local; }

__gshared
{
    Vec!Tok toks; Vec!Lit lits; Vec!Ident idents; Vec!char names;
    uint[] itab; enum IBITS = 18;
    const(char)* src; uint srcLen;
    uint p;                              // token cursor
    ulong statLines, statToks, statFuncs;
}

uint intern(const(char)* s, uint len)
{
    uint h = 2166136261u;
    foreach (i; 0 .. len) h = (h ^ s[i]) * 16777619u;
    for (h &= (1 << IBITS) - 1;; h = (h + 1) & ((1 << IBITS) - 1))
    {
        const id = itab[h];
        if (id == 0) break;
        const e = &idents[id - 1];
        if (e.len == len && memcmp(names.p + e.off, s, len) == 0) return id - 1;
    }
    const off = names.n;
    names.setLen(off + len + 1); memcpy(names.p + off, s, len); names[off + len] = 0;
    const id = idents.push(Ident(off, len, 0, 0, 0, 0));
    itab[h] = id + 1;
    return id;
}
const(char)* identName(uint id) { return names.p + idents[id].off; }

void fatal(const(char)* msg)
{
    uint line = 1;
    const off = p < toks.n ? tokOff[p] : srcLen;
    foreach (i; 0 .. off) if (src[i] == '\n') line++;
    fprintf(stderr, "%s(%u): %s (token kind %d)\n", curFile, line, msg, p < toks.n ? toks[p].k : -1);
    exit(1);
}
__gshared Vec!uint tokOff; __gshared const(char)* curFile;

void lex()
{
    toks.n = 0; tokOff.n = 0;
    const(char)* s = src; const end = src + srcLen;
    void tok(T k, uint v, const(char)* at) { pragma(inline, true); toks.push(Tok(k, v)); tokOff.push(cast(uint)(at - src)); }
    while (s < end)
    {
        const c = *s;
        if (c == ' ' || c == '\t' || c == '\r') { s++; continue; }
        if (c == '\n') { s++; statLines++; continue; }
        const at = s;
        if ((c | 0x20) >= 'a' && (c | 0x20) <= 'z' || c == '_')
        {
            const b = s;
            do s++; while (s < end && ((*s | 0x20) >= 'a' && (*s | 0x20) <= 'z' || *s == '_' || (*s >= '0' && *s <= '9')));
            const id = intern(b, cast(uint)(s - b));
            if (id < keywords.length) tok(cast(T)(T.kModule + id), 0, at); else tok(T.ident, id, at);
            continue;
        }
        if (c >= '0' && c <= '9')
        {
            ulong v = 0; bool hex = false, flt = false;
            if (c == '0' && s + 1 < end && (s[1] | 0x20) == 'x')
            {
                hex = true; s += 2;
                for (;; s++) { const d = *s; if (d >= '0' && d <= '9') v = v * 16 + (d - '0'); else if ((d | 0x20) >= 'a' && (d | 0x20) <= 'f') v = v * 16 + ((d | 0x20) - 'a' + 10); else if (d != '_') break; }
            }
            else
            {
                const b = s;
                for (; *s >= '0' && *s <= '9' || *s == '_'; s++) if (*s != '_') v = v * 10 + (*s - '0');
                if (*s == '.' && s[1] >= '0' && s[1] <= '9') { flt = true; s++; while (*s >= '0' && *s <= '9') s++; }
                if ((*s | 0x20) == 'e' && flt) { s++; if (*s == '-' || *s == '+') s++; while (*s >= '0' && *s <= '9') s++; }
                if (flt || *s == 'f')
                {
                    char[64] buf = void; const n = cast(size_t)(s - b) < 63 ? cast(size_t)(s - b) : 63;
                    memcpy(buf.ptr, b, n); buf[n] = 0;
                    const d = strtod(buf.ptr, null);
                    if (*s == 'f' || *s == 'F') { s++; float f = cast(float)d; uint bits; memcpy(&bits, &f, 4); tok(T.fltlit, lits.push(Lit(bits, tyF32)), at); }
                    else { ulong bits; memcpy(&bits, &d, 8); tok(T.fltlit, lits.push(Lit(bits, tyF64)), at); }
                    continue;
                }
            }
            bool u = false, l = false;
            for (;; s++) { if (*s == 'u' || *s == 'U') u = true; else if (*s == 'L') l = true; else break; }
            uint ty;
            if (!l && !u && v <= int.max) ty = tyI32;
            else if (!l && (hex || u) && v <= uint.max) ty = tyU32;
            else if (!u && v <= long.max) ty = tyI64;
            else ty = tyU64;
            tok(T.intlit, lits.push(Lit(v, ty)), at);
            continue;
        }
        const d = s + 1 < end ? s[1] : 0;
        T two(T single, char c2, T dbl) { pragma(inline, true); if (d == c2) { s += 2; return dbl; } s++; return single; }
        T k;
        switch (c)
        {
            case '(': k = T.lparen; s++; break; case ')': k = T.rparen; s++; break;
            case '{': k = T.lbrace; s++; break; case '}': k = T.rbrace; s++; break;
            case '[': k = T.lbrack; s++; break; case ']': k = T.rbrack; s++; break;
            case ';': k = T.semi; s++; break; case ',': k = T.comma; s++; break;
            case '?': k = T.question; s++; break; case ':': k = T.colon; s++; break; case '~': k = T.tilde; s++; break;
            case '.': k = two(T.dot, '.', T.dotdot); break;
            case '=': k = two(T.assign, '=', T.eq); break;
            case '!': k = two(T.bang, '=', T.ne); break;
            case '*': k = two(T.star, '=', T.starAssign); break;
            case '%': k = two(T.percent, '=', T.percentAssign); break;
            case '^': k = two(T.caret, '=', T.caretAssign); break;
            case '+': k = d == '+' ? T.plusplus : d == '=' ? T.plusAssign : T.plus; s += k == T.plus ? 1 : 2; break;
            case '-': k = d == '-' ? T.minusminus : d == '=' ? T.minusAssign : T.minus; s += k == T.minus ? 1 : 2; break;
            case '&': k = d == '&' ? T.andand : d == '=' ? T.ampAssign : T.amp; s += k == T.amp ? 1 : 2; break;
            case '|': k = d == '|' ? T.oror : d == '=' ? T.pipeAssign : T.pipe; s += k == T.pipe ? 1 : 2; break;
            case '<':
                if (d == '<') { if (s + 2 < end && s[2] == '=') { k = T.shlAssign; s += 3; } else { k = T.shl; s += 2; } }
                else k = two(T.lt, '=', T.le);
                break;
            case '>':
                if (d == '>') { if (s + 2 < end && s[2] == '=') { k = T.shrAssign; s += 3; } else { k = T.shr; s += 2; } }
                else k = two(T.gt, '=', T.ge);
                break;
            case '/':
                if (d == '/') { while (s < end && *s != '\n') s++; continue; }
                if (d == '*') { s += 2; while (s + 1 < end && !(*s == '*' && s[1] == '/')) { if (*s == '\n') statLines++; s++; } s += 2; continue; }
                k = two(T.slash, '=', T.slashAssign);
                break;
            default: fprintf(stderr, "%s: unexpected character '%c'\n", curFile, c); exit(1);
        }
        tok(k, 0, at);
    }
    tok(T.eof, 0, end);
    statToks += toks.n;
}

// ---------------------------------------------------------------- types and declarations

enum : uint { tyVoid, tyBool, tyI8, tyU8, tyI16, tyU16, tyI32, tyU32, tyI64, tyU64, tyF32, tyF64, tyFirstDyn }
immutable ubyte[tyFirstDyn] basicSize = [0, 1, 1, 1, 2, 2, 4, 4, 8, 8, 4, 8];
immutable ubyte[tyFirstDyn] basicIr = [Ty.none, Ty.i32, Ty.i8, Ty.i8, Ty.i16, Ty.i16, Ty.i32, Ty.i32, Ty.i64, Ty.i64, Ty.f32, Ty.f64];
immutable char[tyFirstDyn] basicMangle = ['v', 'b', 'g', 'h', 's', 't', 'i', 'k', 'l', 'm', 'f', 'd'];

struct Type { ubyte kind; bool constElem; uint elem; uint sidx; uint size; }     // kind: 0 basic, 1 slice, 2 struct
struct Member { uint name; bool isMethod; uint ty; uint off; uint fn; }
struct StructInfo { uint name; uint mem0, nmem; uint size; uint ty; }
struct Param { uint name; uint ty; bool isRef; }
struct FnInfo { uint name; uint sidx; uint ret; uint par0, npar; uint body_; uint maxLocals; uint glob; uint kfunc; }

__gshared
{
    Vec!Type types; Vec!uint sliceOf;    // sliceOf[2 * elem + constElem]
    Vec!Member members; Vec!StructInfo structs; Vec!Param params; Vec!FnInfo fns;
    uint modStamp, modName, modFn0;
}

bool isFlt(uint t) { pragma(inline, true); return t == tyF32 || t == tyF64; }
bool isInt(uint t) { pragma(inline, true); return t >= tyBool && t <= tyU64; }
bool isUns(uint t) { pragma(inline, true); return t == tyBool || t == tyU8 || t == tyU16 || t == tyU32 || t == tyU64; }
uint sizeOf(uint t) { pragma(inline, true); return t < tyFirstDyn ? basicSize[t] : types[t].size; }
ubyte irTy(uint t) { pragma(inline, true); return t < tyFirstDyn ? basicIr[t] : Ty.i64; }
bool isSlice(uint t) { pragma(inline, true); return t >= tyFirstDyn && types[t].kind == 1; }
bool isStruct(uint t) { pragma(inline, true); return t >= tyFirstDyn && types[t].kind == 2; }

uint sliceType(uint elem, bool constElem)
{
    const k = 2 * elem + constElem;
    if (sliceOf.n <= k) { const o = sliceOf.n; sliceOf.setLen(k + 16); memset(sliceOf.p + o, 0, (sliceOf.n - o) * 4); }
    if (sliceOf[k]) return sliceOf[k];
    return sliceOf[k] = types.push(Type(1, constElem, elem, 0, 16));
}

T tk() { pragma(inline, true); return toks[p].k; }
void expect(T k) { if (toks[p].k != k) fatal("unexpected token"); p++; }
bool accept(T k) { pragma(inline, true); if (toks[p].k == k) { p++; return true; } return false; }

bool isTypeStart()
{
    const k = tk();
    if (k >= T.kInt && k <= T.kConst) return true;
    if (k == T.ident) { const e = &idents[toks[p].v]; return e.stampMod == modStamp && (e.decl >> 31) && toks[p + 1].k == T.ident; }
    return false;
}

/// Type: basic | struct name | const(Type) | const Type, followed by any number of []
uint parseType(bool* isConst = null)
{
    uint t; bool c = false;
    const k = tk();
    if (k == T.kConst)
    {
        p++; c = true;
        if (accept(T.lparen)) { t = parseType(); expect(T.rparen); } else t = parseType();
    }
    else if (k >= T.kInt && k <= T.kSizeT)
    {
        static immutable uint[T.kSizeT - T.kInt + 1] map = [tyI32, tyU32, tyI64, tyU64, tyF32, tyF64, tyBool, tyVoid, tyU8, tyI8, tyI16, tyU16, tyU64];
        t = map[k - T.kInt]; p++;
    }
    else if (k == T.ident)
    {
        const e = &idents[toks[p].v];
        if (e.stampMod != modStamp || !(e.decl >> 31)) fatal("unknown type");
        t = structs[e.decl & 0x7FFF_FFFF].ty; p++;
    }
    else fatal("type expected");
    while (tk() == T.lbrack && toks[p + 1].k == T.rbrack) { p += 2; t = sliceType(t, c); c = false; }
    if (isConst) *isConst = c;
    return t;
}

void mangleType(uint t, bool constQual)
{
    if (constQual) names.push('x');
    if (t < tyFirstDyn) { names.push(basicMangle[t]); return; }
    if (types[t].kind == 1) { names.push('A'); mangleType(types[t].elem, types[t].constElem); return; }
    const nm = structs[types[t].sidx].name;
    names.push('S'); char[16] b; const n = snprintf(b.ptr, 16, "%u", idents[nm].len); foreach (i; 0 .. n) names.push(b[i]);
    foreach (i; 0 .. idents[nm].len) names.push(identName(nm)[i]);
}

/// The D mangled name, good enough to match dmd's for the signatures the benchmark uses
uint mangleFn(ref FnInfo f)
{
    const start = names.n;
    void lname(uint id) { char[16] b; const n = snprintf(b.ptr, 16, "%u", idents[id].len); foreach (i; 0 .. n) names.push(b[i]); foreach (i; 0 .. idents[id].len) names.push(identName(id)[i]); }
    names.push('_'); names.push('D'); lname(modName);
    if (f.sidx != none) lname(structs[f.sidx].name);
    lname(f.name);
    names.push('F');
    uint[16] at = void;
    foreach (i; 0 .. f.npar)
    {
        const pr = &params[f.par0 + i];
        uint back = none;
        if (pr.ty >= tyFirstDyn && !pr.isRef) foreach (j; 0 .. i) if (j < 16 && params[f.par0 + j].ty == pr.ty && !params[f.par0 + j].isRef) { back = at[j]; break; }
        if (i < 16) at[i] = names.n;
        if (back != none && names.n - back < 26) { names.push('Q'); names.push(cast(char)('a' + names.n - 1 - back)); continue; }
        if (pr.isRef) names.push('K');
        mangleType(pr.ty, pr.isRef);
    }
    names.push('Z'); mangleType(f.ret, false); names.push(0);
    // into kir's string table, where the runner looks
    const off = cast(uint)strtab.length;
    strtab ~= names.p[start .. names.n];
    names.n = start;
    return off;
}

/// A function or method declaration at the cursor: ret name(params) [const] { body }. The body is skipped.
void declFunction(uint sidx)
{
    FnInfo f; f.sidx = sidx;
    f.ret = parseType();
    f.name = toks[p].v; expect(T.ident);
    expect(T.lparen);
    f.par0 = params.n;
    while (tk() != T.rparen)
    {
        Param pr;
        if (accept(T.kRef)) pr.isRef = true;
        pr.ty = parseType();
        pr.name = toks[p].v; expect(T.ident);
        params.push(pr);
        if (!accept(T.comma)) break;
    }
    expect(T.rparen);
    accept(T.kConst);
    f.npar = params.n - f.par0;
    f.body_ = p;
    if (tk() != T.lbrace) fatal("function body expected");
    // skip the body, counting what bounds the number of local variables
    uint depth = 0, n = f.npar + 3;
    do
    {
        switch (toks[p].k)
        {
            case T.lbrace: depth++; break;
            case T.rbrace: depth--; break;
            case T.semi: case T.comma: case T.question: case T.andand: case T.oror: n++; break;
            case T.kForeach: n += 3; break;
            case T.eof: fatal("unterminated function body"); break;
            default: break;
        }
        p++;
    } while (depth);
    f.maxLocals = n;
    const name = mangleFn(f);
    f.glob = cast(uint)globs.length; globs ~= Glob(name, true);
    f.kfunc = cast(uint)funcs.length; funcs ~= Func(name);
    const fi = fns.push(f);
    if (sidx == none) { auto e = &idents[f.name]; e.stampMod = modStamp; e.decl = fi; }
    else members.push(Member(f.name, true, f.ret, 0, fi));
}

void declarations()
{
    p = 0;
    modStamp++;
    modFn0 = fns.n;
    for (;;)
    {
        const k = tk();
        if (k == T.eof) break;
        if (k == T.kModule) { p++; modName = toks[p].v; expect(T.ident); expect(T.semi); continue; }
        if (k == T.kStruct)
        {
            p++;
            StructInfo s; s.name = toks[p].v; expect(T.ident);
            const si = structs.n;
            s.ty = types.push(Type(2, false, 0, si, 0));
            s.mem0 = members.n;
            structs.push(s);
            { auto e = &idents[s.name]; e.stampMod = modStamp; e.decl = si | 0x8000_0000; }
            expect(T.lbrace);
            uint off = 0, maxAlign = 1;
            while (tk() != T.rbrace)
            {
                // a field list is `Type a, b;`; anything with a parenthesis after the name is a method
                const save = p;
                const t = parseType();
                if (toks[p].k == T.ident && toks[p + 1].k == T.lparen) { p = save; declFunction(si); continue; }
                do
                {
                    const sz = sizeOf(t), al = sz > 8 ? 8 : sz;
                    off = (off + al - 1) & ~(al - 1);
                    if (al > maxAlign) maxAlign = al;
                    members.push(Member(toks[p].v, false, t, off, 0)); expect(T.ident);
                    off += sz;
                } while (accept(T.comma));
                expect(T.semi);
            }
            p++;
            structs[si].nmem = members.n - s.mem0;
            structs[si].size = (off + maxAlign - 1) & ~(maxAlign - 1);
            types[s.ty].size = structs[si].size;
            continue;
        }
        declFunction(none);
    }
}

// ---------------------------------------------------------------- function bodies: parse, type and emit SSA in one pass

enum : ubyte { RV, LVAR, LMEM }
struct Val { ubyte kind; uint ty; uint a = none, b = none; int off; }
struct Local { uint ty; ubyte kind; }       // kind: 0 scalar, 1 slice pair, 2 in memory, 3 reference (pointer in a scalar)
struct ScopeEntry { uint id; uint prevStamp, prevLocal; }

__gshared
{
    Vec!Local locals; Vec!ScopeEntry scopeStk; Vec!uint argStk; Vec!uint breakStk;
    uint fnStamp, maxLocals, thisLocal, curStruct, curRet;
    bool dead;
    FnInfo* curFn;
}

uint newLocal(uint ty, ubyte kind)
{
    const i = locals.n;
    if (i >= maxLocals) fatal("too many locals for the estimate");
    locals.push(Local(ty, kind));
    const mem = kind == 2;
    if (syms.length <= i) syms.length = i * 2 + 64;
    syms[i] = Sym(1, 0, cast(ubyte)((isFlt(ty) ? 1 : 0) | (mem ? 16 : 0)), kind == 3 ? 8 : sizeOf(ty));
    symState[i] = mem ? 0 : kind == 1 ? 2 : 1;
    varTy[2 * i] = kind == 0 ? irTy(ty) : Ty.i64; varTy[2 * i + 1] = Ty.i64;
    return i;
}
uint declare(uint id, uint ty, ubyte kind)
{
    const i = newLocal(ty, kind);
    auto e = &idents[id];
    scopeStk.push(ScopeEntry(id, e.stampFn, e.local));
    e.stampFn = fnStamp; e.local = i;
    return i;
}
void popScope(uint mark)
{
    while (scopeStk.n > mark) { const s = scopeStk[--scopeStk.n]; idents[s.id].stampFn = s.prevStamp; idents[s.id].local = s.prevLocal; }
}

void start(uint b) { startBlock(b); dead = false; }
void startDead() { const d = newBlock(); sealBlock(d); startBlock(d); dead = true; }
void jumpTo(uint b) { if (dead) return; endBlock(); B[cur].term = Term.jmp; B[cur].s0 = b; addEdge(cur, b); }
void branch(uint c, uint t, uint f)
{
    if (dead) return;
    endBlock();
    if (isConst(c)) { const dst = constVal(c) ? t : f; B[cur].term = Term.jmp; B[cur].s0 = dst; addEdge(cur, dst); }
    else { B[cur].term = Term.br; B[cur].cond = c; B[cur].s0 = t; B[cur].s1 = f; addEdge(cur, t); addEdge(cur, f); }
}

uint frameAddr(uint local) { return pure_(Op.frameaddr, Ty.i64, 0, 0, local); }
uint addrOf(ref Val v) { return v.off ? binop(Op.add, Ty.i64, v.a, konst(Ty.i64, v.off)) : v.a; }

/// The value of an expression result: variables are read, scalars in memory are loaded; structs stay addresses
Val rv(Val v)
{
    if (v.kind == RV) return v;
    if (v.kind == LVAR)
    {
        const l = &locals[v.a];
        if (l.kind == 0) return Val(RV, v.ty, readVar(2 * v.a, cur));
        if (l.kind == 1) return Val(RV, v.ty, readVar(2 * v.a, cur), readVar(2 * v.a + 1, cur));
        assert(0);
    }
    if (isStruct(v.ty)) return v;
    if (isSlice(v.ty)) return Val(RV, v.ty, load(Ty.i64, Addr(v.a, v.off)), load(Ty.i64, Addr(v.a, v.off + 8)));
    return Val(RV, v.ty, load(irTy(v.ty), Addr(v.a, v.off)));
}

Val convert(Val v, uint to)
{
    const from = v.ty;
    if (from == to) return v;
    if (isInt(from) && isInt(to))
    {
        if (isConst(v.a)) return Val(RV, to, konst(irTy(to), isUns(from) ? constVal(v.a) : cast(ulong)sconstVal(v.a)));
        const fs = sizeOf(from), ts = sizeOf(to);
        if (to == tyBool) return Val(RV, to, cmpop(Cond.ne, irTy(from), v.a, konst(irTy(from), 0)));
        if (ts > fs && (ts == 8 || fs < 4) && from != tyBool) return Val(RV, to, ext(isUns(from) ? Op.zext : Op.sext, irTy(to), v.a, fs * 8));
        return Val(RV, to, v.a);
    }
    if (isInt(from) && isFlt(to))
    {
        if (isConst(v.a))
        {
            const double d = isUns(from) ? cast(double)constVal(v.a) : cast(double)sconstVal(v.a);
            if (to == tyF32) { float f = cast(float)d; uint bits; memcpy(&bits, &f, 4); return Val(RV, to, konst(Ty.f32, bits)); }
            ulong bits; memcpy(&bits, &d, 8); return Val(RV, to, konst(Ty.f64, bits));
        }
        auto w = sizeOf(from) < 4 ? convert(v, tyI32) : v;
        return Val(RV, to, pure_(Op.cvt, irTy(to), w.a, sizeOf(w.ty), 0));
    }
    if (isFlt(from) && (isInt(to) || isFlt(to))) return Val(RV, to, pure_(Op.cvt, irTy(to), v.a, sizeOf(from) | (1 << 8), 0));
    if (isSlice(from) && isSlice(to) && types[from].elem == types[to].elem) return Val(RV, to, v.a, v.b);
    fatal("cannot convert");
    return v;
}

uint commonType(uint a, uint b)
{
    if (a == tyF64 || b == tyF64) return tyF64;
    if (a == tyF32 || b == tyF32) return tyF32;
    if (!isInt(a) || !isInt(b)) fatal("arithmetic on a non-scalar");
    if (sizeOf(a) < 4 || a == tyBool) a = tyI32;
    if (sizeOf(b) < 4 || b == tyBool) b = tyI32;
    if (a == tyU64 || b == tyU64) return tyU64;
    if (a == tyI64 || b == tyI64) return tyI64;
    return a == tyU32 || b == tyU32 ? tyU32 : tyI32;
}

Val binary(T op, Val l, Val r)
{
    if (op == T.shl || op == T.shr)
    {
        const lt = commonType(l.ty, tyI32);
        l = convert(l, lt); r = convert(r, lt);
        return Val(RV, lt, binop(op == T.shl ? Op.shl : isUns(lt) ? Op.shr : Op.sar, irTy(lt), l.a, r.a));
    }
    const ct = commonType(l.ty, r.ty);
    l = convert(l, ct); r = convert(r, ct);
    const ty = irTy(ct);
    if (op >= T.eq && op <= T.ge)
    {
        static immutable Cond[6] sc = [Cond.eq, Cond.ne, Cond.lt, Cond.le, Cond.gt, Cond.ge];
        static immutable Cond[6] uc = [Cond.eq, Cond.ne, Cond.ult, Cond.ule, Cond.ugt, Cond.uge];
        if (isFlt(ct)) return Val(RV, tyBool, pure_(Op.fcmp, ty, l.a, r.a, sc[op - T.eq]));
        return Val(RV, tyBool, cmpop(isUns(ct) ? uc[op - T.eq] : sc[op - T.eq], ty, l.a, r.a));
    }
    if (isFlt(ct))
    {
        Op o;
        switch (op) { case T.plus: o = Op.fadd; break; case T.minus: o = Op.fsub; break; case T.star: o = Op.fmul; break; case T.slash: o = Op.fdiv; break; default: fatal("float operator"); }
        return Val(RV, ct, pure_(o, ty, l.a, r.a, 0));
    }
    Op o;
    switch (op)
    {
        case T.plus: o = Op.add; break; case T.minus: o = Op.sub; break; case T.star: o = Op.mul; break;
        case T.slash: o = isUns(ct) ? Op.udiv : Op.sdiv; break; case T.percent: o = isUns(ct) ? Op.umod : Op.smod; break;
        case T.amp: o = Op.and; break; case T.pipe: o = Op.or; break; case T.caret: o = Op.xor; break;
        default: fatal("operator");
    }
    return Val(RV, ct, binop(o, ty, l.a, r.a));
}

uint condValue(Val v)       // a value usable as a branch condition
{
    if (ins[v.a].op == Op.cmp || ins[v.a].op == Op.fcmp || isConst(v.a)) return v.a;
    if (isFlt(v.ty)) return pure_(Op.fcmp, irTy(v.ty), v.a, konst(irTy(v.ty), 0), Cond.ne);
    return cmpop(Cond.ne, irTy(v.ty), v.a, konst(irTy(v.ty), 0));
}

void assignTo(ref Val lhs, Val v)
{
    v = convert(v, lhs.ty);
    if (lhs.kind == LVAR)
    {
        writeVar(2 * lhs.a, cur, v.a);
        if (locals[lhs.a].kind == 1) writeVar(2 * lhs.a + 1, cur, v.b);
    }
    else if (lhs.kind == LMEM)
    {
        if (isStruct(lhs.ty)) { emitRaw(Op.memcpy, Ty.none, addrOf(lhs), addrOf(v), sizeOf(lhs.ty), Fpinned); clobberMemory(); }
        else if (isSlice(lhs.ty)) { store(Ty.i64, Addr(lhs.a, lhs.off), v.a); store(Ty.i64, Addr(lhs.a, lhs.off + 8), v.b); }
        else store(irTy(lhs.ty), Addr(lhs.a, lhs.off), v.a);
    }
    else fatal("not an lvalue");
}

Val call(uint fi, uint thisAddr)
{
    auto f = &fns[fi];
    const base = argStk.n;
    foreach (i; 0 .. f.npar)
    {
        if (i) expect(T.comma);
        const pr = &params[f.par0 + i];
        Val a = parseAssign();
        if (pr.isRef) { if (a.kind != LMEM) fatal("ref argument must be in memory"); argStk.push(addrOf(a)); }
        else
        {
            a = convert(rv(a), pr.ty);
            if (isStruct(pr.ty)) fatal("struct by value");
            if (a.b != none) argStk.push(a.b);
            argStk.push(a.a);
        }
    }
    expect(T.rparen);
    if (thisAddr != none) argStk.push(thisAddr);
    // the D ABI passes the last argument in the first register
    const first = args.n, count = argStk.n - base;
    foreach (i; 0 .. count) args.push(argStk[argStk.n - 1 - i]);
    argStk.n = base;
    const rty = f.ret == tyVoid ? Ty.none : irTy(f.ret);
    const r = emitRaw(Op.call, rty, first, count, f.glob, Fpinned);
    clobberMemory();
    return Val(RV, f.ret, f.ret == tyVoid ? none : r);
}

Val structLiteral(uint si, Val* dest)
{
    auto s = &structs[si];
    Val d = dest ? *dest : Val(LMEM, s.ty, frameAddr(newLocal(s.ty, 2)));
    uint k = 0;
    foreach (m; s.mem0 .. s.mem0 + s.nmem)
    {
        if (members[m].isMethod) continue;
        if (tk() == T.rparen) break;
        if (k++) expect(T.comma);
        const v = convert(rv(parseAssign()), members[m].ty);
        store(irTy(members[m].ty), Addr(d.a, d.off + members[m].off), v.a);
    }
    expect(T.rparen);
    return d;
}

Val memberOf(Val obj, uint id)
{
    if (isSlice(obj.ty))
    {
        const l = identName(id);
        if (strcmp(l, "length") == 0) { const r = rv(obj); return Val(RV, tyU64, r.a); }
        if (strcmp(l, "ptr") == 0) { const r = rv(obj); return Val(RV, tyU64, r.b); }
        fatal("unknown slice property");
    }
    if (!isStruct(obj.ty)) fatal("no members");
    auto s = &structs[types[obj.ty].sidx];
    foreach (m; s.mem0 .. s.mem0 + s.nmem)
    {
        if (members[m].name != id) continue;
        if (!members[m].isMethod) return Val(LMEM, members[m].ty, obj.a, none, obj.off + members[m].off);
        expect(T.lparen);
        return call(members[m].fn, addrOf(obj));
    }
    fatal("unknown member");
    return obj;
}

Val parsePrimary(Val* dest = null)
{
    const t = toks[p];
    switch (t.k)
    {
        case T.intlit: p++; return Val(RV, lits[t.v].ty, konst(irTy(lits[t.v].ty), lits[t.v].bits));
        case T.fltlit: p++; return Val(RV, lits[t.v].ty, konst(irTy(lits[t.v].ty), lits[t.v].bits));
        case T.kTrue: p++; return Val(RV, tyBool, konst(Ty.i32, 1));
        case T.kFalse: p++; return Val(RV, tyBool, konst(Ty.i32, 0));
        case T.lparen: { p++; const v = parseExpr(); expect(T.rparen); return v; }
        case T.kCast: { p++; expect(T.lparen); const ty = parseType(); expect(T.rparen); return convert(rv(parseUnary()), ty); }
        case T.ident:
        {
            p++;
            auto e = &idents[t.v];
            if (e.stampFn == fnStamp)
            {
                const l = &locals[e.local];
                if (l.kind == 2) return Val(LMEM, l.ty, frameAddr(e.local));
                if (l.kind == 3) return Val(LMEM, l.ty, readVar(2 * e.local, cur));
                return Val(LVAR, l.ty, e.local);
            }
            if (curStruct != none)
            {
                auto s = &structs[curStruct];
                foreach (m; s.mem0 .. s.mem0 + s.nmem)
                    if (members[m].name == t.v) return memberOf(Val(LMEM, s.ty, readVar(2 * thisLocal, cur)), t.v);
            }
            if (e.stampMod == modStamp)
            {
                if (e.decl >> 31) { expect(T.lparen); return structLiteral(e.decl & 0x7FFF_FFFF, dest); }
                expect(T.lparen);
                return call(e.decl, none);
            }
            p--; fatal("undefined identifier");
            break;
        }
        default: fatal("expression expected");
    }
    return Val();
}

Val parsePostfix(Val* dest = null)
{
    Val v = parsePrimary(dest);
    for (;;)
    {
        switch (tk())
        {
            case T.dot: { p++; const id = toks[p].v; expect(T.ident); v = memberOf(v, id); continue; }
            case T.lbrack:
            {
                p++;
                if (!isSlice(v.ty)) fatal("index of a non-slice");
                const s = rv(v);
                const i = convert(rv(parseExpr()), tyU64);
                expect(T.rbrack);
                const et = types[v.ty].elem; const sz = sizeOf(et);
                uint sh = 0; while ((1u << sh) < sz) sh++;
                if ((1u << sh) != sz) fatal("element size");
                const off = sh ? binop(Op.shl, Ty.i64, i.a, konst(Ty.i64, sh)) : i.a;
                v = Val(LMEM, et, binop(Op.add, Ty.i64, s.b, off));
                continue;
            }
            case T.plusplus: case T.minusminus:
            {
                const old = rv(v);
                const one = Val(RV, tyI32, konst(Ty.i32, 1));
                assignTo(v, binary(tk() == T.plusplus ? T.plus : T.minus, old, one));
                p++; v = old; continue;
            }
            default: return v;
        }
    }
}

Val parseUnary(Val* dest = null)
{
    switch (tk())
    {
        case T.minus:
        {
            p++; const v = rv(parseUnary());
            const ct = isFlt(v.ty) ? v.ty : commonType(v.ty, tyI32);
            const c = convert(v, ct);
            if (isFlt(ct)) return Val(RV, ct, pure_(Op.fneg, irTy(ct), c.a, 0, 0));
            return Val(RV, ct, isConst(c.a) ? konst(irTy(ct), 0 - constVal(c.a)) : pure_(Op.neg, irTy(ct), c.a, 0, 0));
        }
        case T.bang: { p++; const v = rv(parseUnary()); return Val(RV, tyBool, cmpop(Cond.eq, irTy(v.ty), v.a, konst(irTy(v.ty), 0))); }
        case T.tilde:
        {
            p++; const v = convert(rv(parseUnary()), commonType(toks[p].k == T.eof ? tyI32 : tyI32, tyI32));
            return Val(RV, v.ty, isConst(v.a) ? konst(irTy(v.ty), ~constVal(v.a)) : pure_(Op.not_, irTy(v.ty), v.a, 0, 0));
        }
        default: return parsePostfix(dest);
    }
}

immutable ubyte[T.max + 1] prec = () {
    ubyte[T.max + 1] t;
    t[T.oror] = 1; t[T.andand] = 2; t[T.pipe] = 3; t[T.caret] = 4; t[T.amp] = 5;
    t[T.eq] = t[T.ne] = t[T.lt] = t[T.le] = t[T.gt] = t[T.ge] = 6;
    t[T.shl] = t[T.shr] = 7; t[T.plus] = t[T.minus] = 8; t[T.star] = t[T.slash] = t[T.percent] = 9;
    return t;
}();

Val parseBinary(uint minPrec, Val* dest = null)
{
    Val l = parseUnary(dest);
    for (;;)
    {
        const op = tk(); const pr = prec[op];
        if (pr < minPrec || pr == 0) return l;
        p++;
        if (op == T.andand || op == T.oror)
        {   // short circuit through a temporary
            const tmp = newLocal(tyBool, 0);
            const c = condValue(rv(l));
            const rhs = newBlock(), join = newBlock();
            writeVar(2 * tmp, cur, konst(Ty.i32, op == T.oror));
            if (op == T.andand) branch(c, rhs, join); else branch(c, join, rhs);
            sealBlock(rhs); start(rhs);
            const r = rv(parseBinary(pr + 1));
            writeVar(2 * tmp, cur, convert(r, tyBool).a);
            jumpTo(join); sealBlock(join); start(join);
            l = Val(RV, tyBool, readVar(2 * tmp, cur));
            continue;
        }
        const r = rv(parseBinary(pr + 1));
        l = binary(op, rv(l), r);
    }
}

Val parseTernary(Val* dest = null)
{
    Val c = parseBinary(1, dest);
    if (tk() != T.question) return c;
    p++;
    const cv = condValue(rv(c));
    const tb = newBlock(), fb = newBlock(), join = newBlock();
    branch(cv, tb, fb);
    sealBlock(tb); sealBlock(fb);
    start(tb);
    const a = rv(parseExpr());
    if (a.b != none || isStruct(a.ty)) fatal("conditional of an aggregate");
    const tmp = newLocal(a.ty, 0);
    writeVar(2 * tmp, cur, a.a);
    jumpTo(join);
    expect(T.colon);
    start(fb);
    const b = convert(rv(parseTernary()), a.ty);
    writeVar(2 * tmp, cur, b.a);
    jumpTo(join); sealBlock(join); start(join);
    return Val(RV, a.ty, readVar(2 * tmp, cur));
}

Val parseAssign(Val* dest = null)
{
    Val l = parseTernary(dest);
    const op = tk();
    if (op == T.assign) { p++; const r = rv(parseAssign(isStruct(l.ty) && l.kind == LMEM ? &l : null)); if (!(isStruct(l.ty) && r.a == l.a && r.off == l.off)) assignTo(l, r); return l; }
    if (op >= T.plusAssign && op <= T.shrAssign)
    {
        static immutable T[10] base = [T.plus, T.minus, T.star, T.slash, T.percent, T.amp, T.pipe, T.caret, T.shl, T.shr];
        p++;
        const old = rv(l);
        const r = rv(parseAssign());
        assignTo(l, binary(base[op - T.plusAssign], old, r));
        return l;
    }
    return l;
}
Val parseExpr() { return parseAssign(); }

void declStatement()
{
    uint ty = none;
    if (tk() == T.kConst && toks[p + 1].k == T.ident && toks[p + 2].k == T.assign) p++;       // const x = e: inferred
    else ty = parseType();
    do
    {
        const id = toks[p].v; expect(T.ident);
        if (ty != none && isStruct(ty))
        {
            const li = declare(id, ty, 2);
            if (accept(T.assign))
            {
                Val d = Val(LMEM, ty, frameAddr(li));
                const v = rv(parseAssign(&d));
                if (!(v.kind == LMEM && v.a == d.a && v.off == 0)) assignTo(d, v);
            }
            continue;
        }
        Val v;
        if (accept(T.assign)) { v = rv(parseAssign()); if (ty != none) v = convert(v, ty); }
        else v = Val(RV, ty, konst(irTy(ty), 0), isSlice(ty) ? konst(Ty.i64, 0) : none);
        if (isStruct(v.ty)) { const li = declare(id, v.ty, 2); Val d = Val(LMEM, v.ty, frameAddr(li)); assignTo(d, v); continue; }
        const li = declare(id, v.ty, isSlice(v.ty) ? 1 : 0);
        writeVar(2 * li, cur, v.a);
        if (isSlice(v.ty)) writeVar(2 * li + 1, cur, v.b);
    } while (accept(T.comma));
    expect(T.semi);
}

void statement()
{
    switch (tk())
    {
        case T.lbrace:
        {
            p++; const mark = scopeStk.n;
            while (tk() != T.rbrace) statement();
            p++; popScope(mark);
            return;
        }
        case T.kIf:
        {
            p++; expect(T.lparen);
            const c = condValue(rv(parseExpr()));
            expect(T.rparen);
            const tb = newBlock(), fb = newBlock();
            branch(c, tb, fb);
            sealBlock(tb); start(tb);
            statement();
            if (accept(T.kElse))
            {
                const join = newBlock();
                jumpTo(join);
                sealBlock(fb); start(fb);
                statement();
                jumpTo(join); sealBlock(join); start(join);
            }
            else { jumpTo(fb); sealBlock(fb); start(fb); }
            return;
        }
        case T.kWhile:
        {
            p++; expect(T.lparen);
            const head = newBlock(), body_ = newBlock(), exit_ = newBlock();
            jumpTo(head); start(head);
            const c = condValue(rv(parseExpr()));
            expect(T.rparen);
            branch(c, body_, exit_);
            sealBlock(body_); start(body_);
            statement();
            jumpTo(head); sealBlock(head); sealBlock(exit_); start(exit_);
            return;
        }
        case T.kFor:
        {
            p++; expect(T.lparen);
            const mark = scopeStk.n;
            if (!accept(T.semi)) { if (isTypeStart()) declStatement(); else { parseExpr(); expect(T.semi); } }
            const head = newBlock(), body_ = newBlock(), exit_ = newBlock();
            jumpTo(head); start(head);
            const c = tk() == T.semi ? konst(Ty.i32, 1) : condValue(rv(parseExpr()));
            expect(T.semi);
            const inc = p;
            for (uint depth = 0; depth || tk() != T.rparen; p++) { if (tk() == T.lparen) depth++; else if (tk() == T.rparen) depth--; }
            p++;
            branch(c, body_, exit_);
            sealBlock(body_); start(body_);
            statement();
            const after = p;
            p = inc; if (tk() != T.rparen) parseExpr();
            p = after;
            jumpTo(head); sealBlock(head); sealBlock(exit_); start(exit_);
            popScope(mark);
            return;
        }
        case T.kForeach:
        {
            p++; expect(T.lparen);
            const id = toks[p].v; expect(T.ident); expect(T.semi);
            const mark = scopeStk.n;
            Val a = rv(parseExpr());
            const head = newBlock(), body_ = newBlock(), exit_ = newBlock();
            if (accept(T.dotdot))
            {
                Val e = rv(parseExpr());
                expect(T.rparen);
                const ct = commonType(a.ty, e.ty);
                a = convert(a, ct); e = convert(e, ct);
                const j = declare(id, ct, 0);
                writeVar(2 * j, cur, a.a);
                jumpTo(head); start(head);
                branch(cmpop(isUns(ct) ? Cond.ult : Cond.lt, irTy(ct), readVar(2 * j, cur), e.a), body_, exit_);
                sealBlock(body_); start(body_);
                statement();
                writeVar(2 * j, cur, binop(Op.add, irTy(ct), readVar(2 * j, cur), konst(irTy(ct), 1)));
            }
            else
            {
                expect(T.rparen);
                if (!isSlice(a.ty)) fatal("foreach over a non-slice");
                const et = types[a.ty].elem; const sz = sizeOf(et);
                uint sh = 0; while ((1u << sh) < sz) sh++;
                const idx = newLocal(tyU64, 0);
                writeVar(2 * idx, cur, konst(Ty.i64, 0));
                jumpTo(head); start(head);
                branch(cmpop(Cond.ult, Ty.i64, readVar(2 * idx, cur), a.a), body_, exit_);
                sealBlock(body_); start(body_);
                const i = readVar(2 * idx, cur);
                const elem = declare(id, et, 0);
                writeVar(2 * elem, cur, load(irTy(et), Addr(binop(Op.add, Ty.i64, a.b, sh ? binop(Op.shl, Ty.i64, i, konst(Ty.i64, sh)) : i), 0)));
                statement();
                writeVar(2 * idx, cur, binop(Op.add, Ty.i64, readVar(2 * idx, cur), konst(Ty.i64, 1)));
            }
            jumpTo(head); sealBlock(head); sealBlock(exit_); start(exit_);
            popScope(mark);
            return;
        }
        case T.kSwitch:
        {
            p++; expect(T.lparen);
            Val v = rv(parseExpr());
            v = convert(v, isUns(v.ty) ? tyU64 : tyI64);
            expect(T.rparen); expect(T.lbrace);
            const wasDead = dead;
            const swb = cur;
            if (!dead) endBlock();
            const exit_ = newBlock();
            breakStk.push(exit_);
            const base = argStk.n;      // (value, block) pairs; the default is kept apart
            uint dflt = none;
            startDead();
            const mark = scopeStk.n;
            while (tk() != T.rbrace)
            {
                if (tk() == T.kCase || tk() == T.kDefault)
                {
                    const cb = newBlock();
                    jumpTo(cb);
                    if (accept(T.kDefault)) dflt = cb;
                    else
                    {
                        p++;
                        const k = rv(parseTernary());
                        if (!isConst(k.a)) fatal("case value must be constant");
                        const kv = convert(k, v.ty);
                        argStk.push(cast(uint)constVal(kv.a)); argStk.push(cast(uint)(constVal(kv.a) >> 32)); argStk.push(cb);
                    }
                    expect(T.colon);
                    start(cb);
                    continue;
                }
                statement();
            }
            p++;
            popScope(mark);
            jumpTo(exit_);
            if (!wasDead)
            {
                const ncase = (argStk.n - base) / 3;
                B[swb].term = Term.sw; B[swb].cond = v.a; B[swb].s0 = swsucc.n; B[swb].s1 = ncase + 1;
                const d = dflt == none ? exit_ : dflt;
                swsucc.push(d); swval.push(0); addEdge(swb, d);
                foreach (k; 0 .. ncase)
                {
                    const cb = argStk[base + 3 * k + 2];
                    swsucc.push(cb); swval.push(cast(long)(argStk[base + 3 * k] | (cast(ulong)argStk[base + 3 * k + 1] << 32))); addEdge(swb, cb);
                }
            }
            foreach (k; 0 .. (argStk.n - base) / 3) sealBlock(argStk[base + 3 * k + 2]);
            if (dflt != none) sealBlock(dflt);
            argStk.n = base;
            breakStk.n--;
            sealBlock(exit_); start(exit_);
            return;
        }
        case T.kBreak:
            p++; expect(T.semi);
            if (!breakStk.n) fatal("break outside a switch");
            jumpTo(breakStk[breakStk.n - 1]);
            startDead();
            return;
        case T.kReturn:
        {
            p++;
            if (accept(T.semi)) { if (!dead) { endBlock(); B[cur].term = Term.ret; } startDead(); return; }
            const v = convert(rv(parseExpr()), curRet);
            expect(T.semi);
            if (!dead) { endBlock(); B[cur].term = Term.retv; B[cur].cond = v.a; B[cur].retHi = none; }
            startDead();
            return;
        }
        case T.semi: p++; return;
        default:
            if (isTypeStart()) { declStatement(); return; }
            parseExpr();
            expect(T.semi);
            return;
    }
}

/// Parse, type and lower one function body into the kernel's SSA arrays
void lowerFunction(ref FnInfo f)
{
    curFn = &f; curStruct = f.sidx; curRet = f.ret;
    F = &funcs[f.kfunc];
    ins.n = 0; blockOf.n = 0; B.n = 0; edges.n = 0; phiops.n = 0; args.n = 0; swsucc.n = 0; swval.n = 0;
    funcUnsupported = false;
    if (++hgen == 0) { hstamp[] = 0; hgen = 1; }
    lastStore.blk = none;
    fnStamp++; locals.n = 0; scopeStk.n = 0; argStk.n = 0; breakStk.n = 0;
    maxLocals = f.maxLocals;
    nvar = 2 * maxLocals;
    symState.setLen(maxLocals); varTy.setLen(nvar);
    cur = 0;
    entry = newBlock();
    sealBlock(entry); start(entry);
    uint nip = 0, nfp = 0;
    uint newParam(ubyte ty) { const k = isFloat(ty) ? nfp++ : nip++; return emitRaw(Op.param, ty, k, 0, nip + nfp - 1, Fpinned); }
    if (f.sidx != none) { thisLocal = newLocal(tyU64, 0); writeVar(2 * thisLocal, entry, newParam(Ty.i64)); }
    foreach_reverse (i; 0 .. f.npar)
    {
        const pr = &params[f.par0 + i];
        if (pr.isRef) { const l = declare(pr.name, pr.ty, 3); writeVar(2 * l, entry, newParam(Ty.i64)); }
        else if (isSlice(pr.ty)) { const l = declare(pr.name, pr.ty, 1); writeVar(2 * l, entry, newParam(Ty.i64)); writeVar(2 * l + 1, entry, newParam(Ty.i64)); }
        else if (isStruct(pr.ty)) fatal("struct parameter by value");
        else { const l = declare(pr.name, pr.ty, 0); writeVar(2 * l, entry, newParam(irTy(pr.ty))); }
    }
    const b0 = newBlock();
    jumpTo(b0); sealBlock(b0); start(b0);
    p = f.body_;
    statement();
    if (!dead)
    {
        endBlock();
        if (f.ret == tyVoid) B[cur].term = Term.ret;
        else { B[cur].term = Term.retv; B[cur].cond = konst(irTy(f.ret), 0); B[cur].retHi = none; }
    }
    popScope(0);
    foreach (i; 0 .. B.n) if (!B[i].sealed) sealBlock(i);
    phiNext.setLen(ins.n);
    statIns += ins.n;
    F.sym0 = 0; F.nsym = locals.n;
    statFuncs++;
}

// ---------------------------------------------------------------- driver

__gshared ulong[6] tStage;

void compileFile(const(char)* path, int upto)
{
    ulong t0 = llvm_readcyclecounter();
    curFile = path;
    auto f = fopen(path, "rb"); if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(1); }
    fseek(f, 0, SEEK_END); srcLen = cast(uint)ftell(f); fseek(f, 0, SEEK_SET);
    static __gshared char* buf; static __gshared uint bufCap;
    if (bufCap < srcLen + 16) { bufCap = srcLen * 2 + 4096; buf = cast(char*)realloc(buf, bufCap); }
    if (fread(buf, 1, srcLen, f) != srcLen) { fprintf(stderr, "cannot read %s\n", path); exit(1); }
    fclose(f);
    memset(buf + srcLen, 0, 16);
    src = buf;
    ulong t1 = llvm_readcyclecounter(); tStage[0] += t1 - t0;
    lex();
    ulong t2 = llvm_readcyclecounter(); tStage[1] += t2 - t1;
    declarations();
    ulong t3 = llvm_readcyclecounter(); tStage[2] += t3 - t2;
    funcCode.length = funcs.length; funcOk.length = funcs.length; funcRel0.length = funcs.length; funcRel1.length = funcs.length;
    foreach (fi; modFn0 .. fns.n)
    {
        ulong a = llvm_readcyclecounter();
        lowerFunction(fns[fi]);
        const kf = fns[fi].kfunc;
        funcCode[kf] = uint.max;
        ulong b = llvm_readcyclecounter(); tStage[3] += b - a;
        if (upto < 1) continue;
        analyzeCfg(); gvnLicm(); dce();
        ulong c = llvm_readcyclecounter(); tStage[4] += c - b;
        if (upto < 2) continue;
        layout(); liveness(); regalloc();
        funcRel0[kf] = relocs.n;
        funcCode[kf] = emit();
        funcRel1[kf] = relocs.n;
        funcOk[kf] = true;
        if (dumpFn && strstr(strtab.ptr + funcs[kf].name, dumpFn)) { import kprint; printFunc(); auto o = fopen("/tmp/kfunc.bin", "wb"); fwrite(code.p + funcCode[kf], 1, code.n - funcCode[kf], o); fclose(o); }
        ulong d = llvm_readcyclecounter(); tStage[5] += d - c;
    }
}
__gshared const(char)* dumpFn;

int main(string[] dargs)
{
    import std.string : toStringz;
    const argc = cast(int)dargs.length; auto argv = new const(char)*[argc]; foreach (i, a; dargs) argv[i] = a.toStringz;
    import core.sys.posix.time;
    static ulong now() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1_000_000_000UL + t.tv_nsec; }
    itab = (cast(uint*)calloc(1 << IBITS, 4))[0 .. 1 << IBITS];
    foreach (k; keywords) intern(k.ptr, cast(uint)k.length);
    foreach (i; 0 .. tyFirstDyn) types.push(Type(0, false, 0, 0, basicSize[i]));
    int upto = 2; bool run = false, bench = false;
    const t0 = now();
    foreach (i; 1 .. argc)
    {
        const a = argv[i];
        if (strcmp(a, "--fe") == 0) upto = 0;
        else if (strcmp(a, "--opt") == 0) upto = 1;
        else if (strcmp(a, "--run") == 0) run = true;
        else if (strcmp(a, "--bench") == 0) bench = true;
        else if (strncmp(a, "--dump=", 7) == 0) dumpFn = a + 7;
        else compileFile(a, upto);
    }
    const dt = (now() - t0) / 1e9;
    if (run || bench) { runAll(true, bench); return 0; }
    ulong tot = 0; foreach (t; tStage) tot += t;
    fprintf(stderr, "%llu lines, %llu tokens, %llu functions, %llu code bytes in %.3f s: %.0f lines/s, %.3f us per line\n",
        statLines, statToks, statFuncs, statCodeBytes, dt, statLines / dt, dt * 1e6 / statLines);
    static immutable names = ["read file", "lex", "declarations", "bodies to SSA", "optimise", "allocate and emit"];
    foreach (i, nm; names) fprintf(stderr, "  %-18s %5.1f%%  %7.0f cycles/line\n", nm.ptr, 100.0 * tStage[i] / tot, cast(double)tStage[i] / statLines);
    return 0;
}
