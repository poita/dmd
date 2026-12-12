/// Loader for the IR dumps written by dmd (DMD_IRDUMP): expression trees per basic block, as the glue layer hands them to the backend.
module kir;
import core.stdc.stdio, core.stdc.stdlib, core.stdc.string;

enum E : ubyte  // input tree operators the kernel understands; everything else is `other`
{
    other, add, min, mul, div, mod, shr, shl, and, xor, or, ashr, not, bool_, com, cond, comma, oror, andand, ind, addr, neg,
    streq, negass, postinc, postdec, eq, addass, minass, mulass, divass, modass, shrass, shlass, andass, xorass, orass, ashrass,
    le, gt, lt, ge, eqeq, ne,
    s16_32, u16_32, _32_16, u8_16, s8_16, _16_8, u32_64, s32_64, _64_32, u64_128, s64_128, _128_64, msw,
    d_f, f_d, s32_d, d_s32, u32_d, d_u32, s64_d, d_s64, u64_d, d_u64,
    param, call, ucall, callns, ucallns, strpar, const_, relconst, var, colon, colon2, string_, nullptr, info, ctor, dtor, mark, dctor, ddtor,
    pair, rpair, halt, memset, memcpy, sqrt, abs, void_, bt, btst, popcnt, bsf, bsr, bswap, rol, ror,
}
struct OpName { string nm; int ar; E e; }
immutable OpName[] opnames = [
    {"+",2,E.add},{"-",2,E.min},{"*",2,E.mul},{"/",2,E.div},{"%",2,E.mod},{">>>",2,E.shr},{"<<",2,E.shl},{"&",2,E.and},{"^",2,E.xor},{"|",2,E.or},{">>",2,E.ashr},
    {"!",1,E.not},{"bool",1,E.bool_},{"~",1,E.com},{"?",2,E.cond},{",",2,E.comma},{"||",2,E.oror},{"&&",2,E.andand},{"*",1,E.ind},{"&",1,E.addr},{"-",1,E.neg},
    {"streq",2,E.streq},{"negass",1,E.negass},{"++",2,E.postinc},{"--",2,E.postdec},{"=",2,E.eq},{"+=",2,E.addass},{"-=",2,E.minass},{"*=",2,E.mulass},{"/=",2,E.divass},
    {"%=",2,E.modass},{">>>=",2,E.shrass},{"<<=",2,E.shlass},{"&=",2,E.andass},{"^=",2,E.xorass},{"|=",2,E.orass},{">>=",2,E.ashrass},
    {"<=",2,E.le},{">",2,E.gt},{"<",2,E.lt},{">=",2,E.ge},{"==",2,E.eqeq},{"!=",2,E.ne},
    {"s16_32",1,E.s16_32},{"u16_32",1,E.u16_32},{"32_16",1,E._32_16},{"u8_16",1,E.u8_16},{"s8_16",1,E.s8_16},{"16_8",1,E._16_8},{"u32_64",1,E.u32_64},{"s32_64",1,E.s32_64},
    {"64_32",1,E._64_32},{"u64_128",1,E.u64_128},{"s64_128",1,E.s64_128},{"128_64",1,E._128_64},{"msw",1,E.msw},
    {"d_f",1,E.d_f},{"f_d",1,E.f_d},{"s32_d",1,E.s32_d},{"d_s32",1,E.d_s32},{"u32_d",1,E.u32_d},{"d_u32",1,E.d_u32},{"s64_d",1,E.s64_d},{"d_s64",1,E.d_s64},{"u64_d",1,E.u64_d},{"d_u64",1,E.d_u64},
    {"param",2,E.param},{"call",2,E.call},{"ucall",1,E.ucall},{"callns",2,E.callns},{"ucallns",1,E.ucallns},{"strpar",1,E.strpar},{"const",0,E.const_},{"relconst",0,E.relconst},{"var",0,E.var},
    {"colon",2,E.colon},{"colon2",2,E.colon2},{"string",0,E.string_},{"nullptr",0,E.nullptr},{"info",2,E.info},{"ctor",1,E.ctor},{"dtor",1,E.dtor},{"mark",1,E.mark},{"dctor",1,E.dctor},{"ddtor",1,E.ddtor},
    {"pair",2,E.pair},{"rpair",2,E.rpair},{"halt",0,E.halt},{"memset",2,E.memset},{"memcpy",2,E.memcpy},{"sqrt",1,E.sqrt},{"abs",1,E.abs},{"void",1,E.void_},
    {"bt",2,E.bt},{"btst",2,E.btst},{"popcnt",1,E.popcnt},{"bsf",1,E.bsf},{"bsr",1,E.bsr},{"bswap",1,E.bswap},{"<<|",2,E.rol},{">>|",2,E.ror}];

struct Node          // 32 bytes; children: e1 is always this+1, e2 is an index
{
    E op; ubyte rawop; ubyte tyb; ubyte fl;   // fl: 1 floating, 2 unsigned, 4 vector
    uint sz;
    int e2;         // index of second child (binary), or -1
    int sym;        // var/relconst: >= 0 local symbol index, < 0: -(global id + 1)
    long off;       // var/relconst offset; const: low 64 bits
    ulong hi;       // const: high 64 bits
}
struct Sym { ubyte sclass, tyb, fl; uint size; }   // fl: 1 float, 2 unsigned, 4 vector, 8 regcand, 16 aggregate
struct Blk { ubyte bc; uint succ0, nsucc; uint sw0, nsw; int elem; }  // elem: root node index or -1
struct Func { uint name; uint sym0, nsym; uint blk0, nblk; uint node0, nnode; ubyte retty; }
struct Glob { uint name; bool isFunc; }

__gshared
{
    Node[] nodes; Sym[] syms; Blk[] blks; uint[] succs; long[] swvals; Func[] funcs; Glob[] globs;
    char[] strtab; string[] rawnames; ubyte[] arity; E[] opmap; ulong[256] rawhist;
}

const(char)[] str(uint off) { return strtab[off .. off + strlen(strtab.ptr + off)]; }

private struct Rd
{
    ubyte* p, end;
    T get(T)() { T v; memcpy(&v, p, T.sizeof); p += T.sizeof; return v; }
    uint getStr(size_t n) { uint o = cast(uint)strtab.length; strtab ~= cast(char[])p[0 .. n]; strtab ~= '\0'; p += n; return o; }
}

private void rdElem(ref Rd r)
{
    const me = nodes.length;
    Node n;
    n.rawop = r.get!ubyte; n.op = opmap[n.rawop]; n.tyb = r.get!ubyte; n.fl = r.get!ubyte; n.sz = r.get!uint; n.e2 = -1;
    rawhist[n.rawop]++;
    nodes ~= n;
    if (n.op == E.var || n.op == E.relconst)
    {
        int idx = r.get!int; long off = r.get!long;
        if (idx < -0x4000_0000)
        {
            const id = cast(uint)(idx - int.min);
            const nl = r.get!ushort; Glob g; g.name = r.getStr(nl); g.isFunc = r.get!ubyte != 0;
            assert(id == globs.length); globs ~= g;
            idx = -cast(int)id - 1;
        }
        nodes[me].sym = idx; nodes[me].off = off;
    }
    else if (n.op == E.const_) { nodes[me].off = r.get!long; nodes[me].hi = r.get!ulong; }
    else if (arity[n.rawop] == 2) { rdElem(r); nodes[me].e2 = cast(int)nodes.length; rdElem(r); }
    else if (arity[n.rawop] == 1) rdElem(r);
}

void load(const(char)* path)
{
    auto f = fopen(path, "rb"); assert(f, "cannot open dump");
    fseek(f, 0, SEEK_END); const len = ftell(f); fseek(f, 0, SEEK_SET);
    auto buf = cast(ubyte*)malloc(len); fread(buf, 1, len, f); fclose(f);
    auto r = Rd(buf, buf + len);
    { const mg = r.get!uint; if (mg != 0x4B524449) assert(0); }
    const nop = r.get!uint;
    foreach (i; 0 .. nop)
    {
        const nl = r.get!ubyte; string nm = cast(string)r.p[0 .. nl].idup; r.p += nl;
        rawnames ~= nm; arity ~= r.get!ubyte; r.get!ubyte;
        E e = E.other;
        foreach (ref on; opnames) if (on.nm == nm && on.ar == arity[$ - 1]) e = on.e;
        opmap ~= e;
    }
    while (r.p < r.end)
    {
        { const mg = r.get!uint; if (mg != 0x434E5546) assert(0); }
        Func fn; const nl = r.get!ushort; fn.name = r.getStr(nl); fn.retty = r.get!ubyte;
        fn.sym0 = cast(uint)syms.length; fn.nsym = r.get!uint;
        foreach (i; 0 .. fn.nsym) { Sym s; s.sclass = r.get!ubyte; s.tyb = r.get!ubyte; s.fl = r.get!ubyte; s.size = r.get!uint; syms ~= s; }
        fn.blk0 = cast(uint)blks.length; fn.nblk = r.get!uint; fn.node0 = cast(uint)nodes.length;
        foreach (i; 0 .. fn.nblk)
        {
            Blk b; b.bc = r.get!ubyte; b.nsucc = r.get!uint; b.succ0 = cast(uint)succs.length;
            foreach (k; 0 .. b.nsucc) succs ~= r.get!uint;
            if (b.bc == 7) { b.nsw = r.get!uint; b.sw0 = cast(uint)swvals.length; foreach (k; 0 .. b.nsw) swvals ~= r.get!long; }
            b.elem = -1;
            if (r.get!ubyte) { b.elem = cast(int)nodes.length; rdElem(r); }
            blks ~= b;
        }
        fn.nnode = cast(uint)nodes.length - fn.node0;
        funcs ~= fn;
    }
    free(buf);
}
