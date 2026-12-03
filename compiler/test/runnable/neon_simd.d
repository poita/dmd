/* Tests of core.simd on AArch64, where it is done with NEON: the vector
 * operators, and the result of each __simd opcode, which is what the x86
 * instruction computes. The expected results of the opcodes were taken from x86-64.
 */
version (AArch64) {} else
{
    extern(C) int main() { return 0; }
}

version (AArch64):

import core.simd;
extern(C) int printf(const char*, ...);

__gshared int failures;
void check(T, size_t N)(const T[N] got, const T[N] want, int line = __LINE__)
{
    foreach (i; 0 .. N)
        if (got[i] != want[i] && !(got[i] != got[i] && want[i] != want[i]))
        {
            printf("line %d lane %d: got %lld want %lld\n", line, cast(int)i, cast(long)got[i], cast(long)want[i]);
            ++failures;
            return;
        }
}

T id(T)(T x) { return x; }

void testFloat()
{
    float4 a = [1, 2, 3, 4];
    float4 b = id!float4([10, 20, 30, 40]);
    check((a + b).array, [11f, 22, 33, 44]);
    check((b - a).array, [9f, 18, 27, 36]);
    check((a * b).array, [10f, 40, 90, 160]);
    check((b / a).array, [10f, 10, 10, 10]);
    check((-a).array, [-1f, -2, -3, -4]);
    float4 c = a;
    c += b; check(c.array, [11f, 22, 33, 44]);
    c -= a; check(c.array, [10f, 20, 30, 40]);
    c *= a; check(c.array, [10f, 40, 90, 160]);
    c /= b; check(c.array, [1f, 2, 3, 4]);
    float f = id(2.5f);
    float4 d = f;
    check(d.array, [2.5f, 2.5f, 2.5f, 2.5f]);
    float4 e = 7;
    check(e.array, [7f, 7, 7, 7]);
    double2 x = [1.5, -2.5];
    double2 y = id!double2([0.5, 0.5]);
    check((x + y).array, [2.0, -2.0]);
    check((x * y).array, [0.75, -1.25]);
    check((x / y).array, [3.0, -5.0]);
    check((x - y).array, [1.0, -3.0]);
    double g = id(3.0);
    double2 z = g;
    check(z.array, [3.0, 3.0]);
    // comparisons give masks
    int4 m = cast(int4)(a < float4([2, 2, 5, 1]));
    check(m.array, [-1, 0, -1, 0]);
    m = cast(int4)(a == float4([1, 0, 3, 0]));
    check(m.array, [-1, 0, -1, 0]);
    m = cast(int4)(a != float4([1, 0, 3, 0]));
    check(m.array, [0, -1, 0, -1]);
    m = cast(int4)(a >= float4([1, 3, 3, 5]));
    check(m.array, [-1, 0, -1, 0]);
    m = cast(int4)(a > float4([0, 3, 2, 5]));
    check(m.array, [-1, 0, -1, 0]);
    m = cast(int4)(a <= float4([1, 1, 3, 3]));
    check(m.array, [-1, 0, -1, 0]);
}

void testInt(V, E)()
{
    enum N = 16 / E.sizeof;
    E[N] av, bv;
    foreach (i; 0 .. N) { av[i] = cast(E)(i * 3 + 1); bv[i] = cast(E)(i + 2); }
    V a; a.array = av;
    V b0; b0.array = bv;
    V b = id!V(b0);
    E[N] w;
    foreach (i; 0 .. N) w[i] = cast(E)(av[i] + bv[i]);
    check((a + b).array, w);
    foreach (i; 0 .. N) w[i] = cast(E)(av[i] - bv[i]);
    check((a - b).array, w);
    static if (E.sizeof < 8)
    {
        foreach (i; 0 .. N) w[i] = cast(E)(av[i] * bv[i]);
        check((a * b).array, w);
    }
    foreach (i; 0 .. N) w[i] = cast(E)(av[i] & bv[i]);
    check((a & b).array, w);
    foreach (i; 0 .. N) w[i] = cast(E)(av[i] | bv[i]);
    check((a | b).array, w);
    foreach (i; 0 .. N) w[i] = cast(E)(av[i] ^ bv[i]);
    check((a ^ b).array, w);
    foreach (i; 0 .. N) w[i] = cast(E)(~av[i]);
    check((~a).array, w);
    foreach (i; 0 .. N) w[i] = cast(E)(-av[i]);
    check((-a).array, w);
    V c = a;
    c += b;
    foreach (i; 0 .. N) w[i] = cast(E)(av[i] + bv[i]);
    check(c.array, w);
    c ^= b;
    foreach (i; 0 .. N) w[i] = cast(E)((av[i] + bv[i]) ^ bv[i]);
    check(c.array, w);
    E s = id(cast(E)5);
    V d = s;
    foreach (i; 0 .. N) w[i] = 5;
    check(d.array, w);
    // compare
    V lo = cast(E)4;
    V r = cast(V)(a > lo);
    foreach (i; 0 .. N) w[i] = av[i] > 4 ? cast(E)-1 : 0;
    check(r.array, w);
    r = cast(V)(a <= lo);
    foreach (i; 0 .. N) w[i] = av[i] <= 4 ? cast(E)-1 : 0;
    check(r.array, w);
    r = cast(V)(a == b);
    foreach (i; 0 .. N) w[i] = av[i] == bv[i] ? cast(E)-1 : 0;
    check(r.array, w);
    // negative values compare by signedness
    V neg = cast(E)-1;
    r = cast(V)(neg < lo);
    foreach (i; 0 .. N) w[i] = cast(E)-1 < cast(E)4 ? cast(E)-1 : 0;
    check(r.array, w);
    // shifts by lanes
    V sh = cast(E)2;
    foreach (i; 0 .. N) w[i] = cast(E)(av[i] << 2);
    check((a << sh).array, w);
    foreach (i; 0 .. N) w[i] = cast(E)(neg.array[i] >> 2);
    check((neg >> sh).array, w);
    static if (E.sizeof == 1) alias U = ubyte; else static if (E.sizeof == 2) alias U = ushort;
    else static if (E.sizeof == 4) alias U = uint; else alias U = ulong;
    foreach (i; 0 .. N) w[i] = cast(E)(cast(U)neg.array[i] >>> 2);   // lane by lane, of the lanes' size
    check((neg >>> sh).array, w);
    // element access
    V e = a;
    e.array[1] = 99;
    w = av; w[1] = 99;
    check(e.array, w);
    E sum = 0;
    foreach (i; 0 .. N) sum += e[i];
    E wsum = 0;
    foreach (i; 0 .. N) wsum += w[i];
    if (sum != wsum) { printf("sum %d\n", __LINE__); ++failures; }
}

// many vector arguments, some on the stack
float4 many(float4 a, float4 b, float4 c, float4 d, float4 e, float4 f, float4 g, float4 h, float4 i, float4 j)
{
    return a + b + c + d + e + f + g + h + i + j;
}

struct S { float4 a; int4 b; }
S makeS(float x) { S s; s.a = x; s.b = cast(int)x; return s; }

int4 mix(int x, int4 v, double d, int4 w) { return v + w + x + cast(int)d; }

void testCalls()
{
    float4 one = 1;
    float4 r = many(one, one, one, one, one, one, one, one, one, one);
    check(r.array, [10f, 10, 10, 10]);
    S s = makeS(3);
    check(s.a.array, [3f, 3, 3, 3]);
    check(s.b.array, [3, 3, 3, 3]);
    int4 m = mix(1, [1, 2, 3, 4], 2.0, [10, 20, 30, 40]);
    check(m.array, [14, 25, 36, 47]);
    float4[3] arr;
    arr[1] = one;
    arr[2] = arr[1] + one;
    check(arr[2].array, [2f, 2, 2, 2]);
}

void testCasts()
{
    float4 f = [1.0f, -2.0f, 0.0f, 3.5f];
    int4 bits = cast(int4)f;
    check(bits.array, [0x3F800000, cast(int)0xC0000000, 0, 0x40600000]);
    ubyte16 b = cast(ubyte16)bits;
    if (b[3] != 0x3F) { printf("cast %d\n", __LINE__); ++failures; }
    void16 v = f;
    float4 g = cast(float4)v;
    check(g.array, f.array);
}

void testUnaligned()
{
    ubyte[40] buf;
    foreach (i, ref x; buf) x = cast(ubyte)i;
    foreach (off; 0 .. 16)
    {
        ubyte16 v = loadUnaligned(cast(ubyte16*)(buf.ptr + off));
        foreach (i; 0 .. 16)
            if (v[i] != off + i) { printf("loadUnaligned %d %d\n", cast(int)off, cast(int)i); ++failures; break; }
        ubyte16 w = cast(ubyte)0xAA;
        storeUnaligned(cast(ubyte16*)(buf.ptr + 20), w);
        if (buf[20] != 0xAA || buf[35] != 0xAA || buf[36] != 36 || buf[19] != 19)
        { printf("storeUnaligned\n"); ++failures; }
        foreach (i, ref x; buf) x = cast(ubyte)i;
    }
}

int testOps()
{
    testFloat();
    testInt!(byte16, byte)();
    testInt!(ubyte16, ubyte)();
    testInt!(short8, short)();
    testInt!(ushort8, ushort)();
    testInt!(int4, int)();
    testInt!(uint4, uint)();
    testInt!(long2, long)();
    testInt!(ulong2, ulong)();
    testCalls();
    testCasts();
    testUnaligned();
    return failures;
}

/********* the __simd opcodes ************/

struct E { string name; int imm, set; ulong lo, hi; bool nanOrRange; }
__gshared size_t next;
void show(const char* n, int imm, int set, void16 v)
{
    ulong2 u = cast(ulong2)v;
    if (imm == -1) { u.ptr[0] &= 0xFFFF_FFFF; u.ptr[1] = 0; }   // only the low lane is defined
    if (imm == -2) u.ptr[1] = 0;
    const x = expected[next++];
    if (x.imm != imm || x.set != set)
    {
        printf("table out of step at %s\n", n);
        ++failures;
    }
    // x86 and AArch64 differ in the sign of a default NaN, and in the result of a
    // conversion of a float out of the range of an int
    else if ((u.array[0] != x.lo || u.array[1] != x.hi) && !x.nanOrRange)
    {
        printf("%s %d %d: got %016llx %016llx want %016llx %016llx\n", n, imm, set,
            u.array[0], u.array[1], x.lo, x.hi);
        ++failures;
    }
}
__gshared float4[3] FA = [[1.5f, -2.25f, 3.0f, 1e10f], [-0.5f, 8.75f, 2.5f, -3.5f], [2.5f, -1.5f, 0.0f, -0.0f]];
__gshared float4[3] FB = [[4.0f, 0.5f, -7.5f, 3.0f], [0.25f, 8.75f, -2.5f, 100.0f], [-2.5f, 1.5f, 3.5f, 0.0f]];
__gshared double2[3] DA = [[1.5, -2.25], [-0.5, 1e300], [2.5, -1.5]];
__gshared double2[3] DB = [[4.0, 0.5], [0.25, -1e-300], [-3.5, 2.5]];
__gshared ubyte16[3] IA, IB;
void init()
{
    uint x = 12345;
    foreach (s; 0 .. 3)
        foreach (i; 0 .. 16)
        {
            x = x * 1103515245 + 12345; IA[s].ptr[i] = cast(ubyte)(x >> 16);
            x = x * 1103515245 + 12345; IB[s].ptr[i] = cast(ubyte)(x >> 16);
        }
    IA[2] = cast(ubyte)0x80; IB[2].ptr[0] = 0x7F; IB[2].ptr[1] = 0xFF;
    // small shift counts
    foreach (i; 0 .. 16) IA[1].ptr[i] &= 0x8F;
}
void16 fa(int s, bool d) { return d ? cast(void16)DA[s] : cast(void16)FA[s]; }
void16 fb(int s, bool d) { return d ? cast(void16)DB[s] : cast(void16)FB[s]; }
int testOpcodes()
{
    init();
    foreach (s; 0 .. 3)
    {
        show("ADDPS", 0, s, __simd(XMM.ADDPS, fa(s,false), fb(s,false)));
        show("ADDPD", 0, s, __simd(XMM.ADDPD, fa(s,true), fb(s,true)));
        show("ADDSS", 0, s, __simd(XMM.ADDSS, fa(s,false), fb(s,false)));
        show("ADDSD", 0, s, __simd(XMM.ADDSD, fa(s,true), fb(s,true)));
        show("SUBPS", 0, s, __simd(XMM.SUBPS, fa(s,false), fb(s,false)));
        show("SUBPD", 0, s, __simd(XMM.SUBPD, fa(s,true), fb(s,true)));
        show("SUBSS", 0, s, __simd(XMM.SUBSS, fa(s,false), fb(s,false)));
        show("SUBSD", 0, s, __simd(XMM.SUBSD, fa(s,true), fb(s,true)));
        show("MULPS", 0, s, __simd(XMM.MULPS, fa(s,false), fb(s,false)));
        show("MULPD", 0, s, __simd(XMM.MULPD, fa(s,true), fb(s,true)));
        show("MULSS", 0, s, __simd(XMM.MULSS, fa(s,false), fb(s,false)));
        show("MULSD", 0, s, __simd(XMM.MULSD, fa(s,true), fb(s,true)));
        show("DIVPS", 0, s, __simd(XMM.DIVPS, fa(s,false), fb(s,false)));
        show("DIVPD", 0, s, __simd(XMM.DIVPD, fa(s,true), fb(s,true)));
        show("DIVSS", 0, s, __simd(XMM.DIVSS, fa(s,false), fb(s,false)));
        show("DIVSD", 0, s, __simd(XMM.DIVSD, fa(s,true), fb(s,true)));
        show("MAXPS", 0, s, __simd(XMM.MAXPS, fa(s,false), fb(s,false)));
        show("MAXPD", 0, s, __simd(XMM.MAXPD, fa(s,true), fb(s,true)));
        show("MAXSS", 0, s, __simd(XMM.MAXSS, fa(s,false), fb(s,false)));
        show("MAXSD", 0, s, __simd(XMM.MAXSD, fa(s,true), fb(s,true)));
        show("MINPS", 0, s, __simd(XMM.MINPS, fa(s,false), fb(s,false)));
        show("MINPD", 0, s, __simd(XMM.MINPD, fa(s,true), fb(s,true)));
        show("MINSS", 0, s, __simd(XMM.MINSS, fa(s,false), fb(s,false)));
        show("MINSD", 0, s, __simd(XMM.MINSD, fa(s,true), fb(s,true)));
        show("ADDSUBPS", 0, s, __simd(XMM.ADDSUBPS, fa(s,false), fb(s,false)));
        show("ADDSUBPD", 0, s, __simd(XMM.ADDSUBPD, fa(s,true), fb(s,true)));
        show("HADDPS", 0, s, __simd(XMM.HADDPS, fa(s,false), fb(s,false)));
        show("HADDPD", 0, s, __simd(XMM.HADDPD, fa(s,true), fb(s,true)));
        show("HSUBPS", 0, s, __simd(XMM.HSUBPS, fa(s,false), fb(s,false)));
        show("HSUBPD", 0, s, __simd(XMM.HSUBPD, fa(s,true), fb(s,true)));
        show("ANDPS", 0, s, __simd(XMM.ANDPS, fa(s,false), fb(s,false)));
        show("ANDPD", 0, s, __simd(XMM.ANDPD, fa(s,true), fb(s,true)));
        show("ANDNPS", 0, s, __simd(XMM.ANDNPS, fa(s,false), fb(s,false)));
        show("ANDNPD", 0, s, __simd(XMM.ANDNPD, fa(s,true), fb(s,true)));
        show("ORPS", 0, s, __simd(XMM.ORPS, fa(s,false), fb(s,false)));
        show("ORPD", 0, s, __simd(XMM.ORPD, fa(s,true), fb(s,true)));
        show("XORPS", 0, s, __simd(XMM.XORPS, fa(s,false), fb(s,false)));
        show("XORPD", 0, s, __simd(XMM.XORPD, fa(s,true), fb(s,true)));
        show("UNPCKLPS", 0, s, __simd(XMM.UNPCKLPS, fa(s,false), fb(s,false)));
        show("UNPCKLPD", 0, s, __simd(XMM.UNPCKLPD, fa(s,true), fb(s,true)));
        show("UNPCKHPS", 0, s, __simd(XMM.UNPCKHPS, fa(s,false), fb(s,false)));
        show("UNPCKHPD", 0, s, __simd(XMM.UNPCKHPD, fa(s,true), fb(s,true)));
        show("MOVLHPS", 0, s, __simd(XMM.MOVLHPS, fa(s,false), fb(s,false)));
        show("MOVHLPS", 0, s, __simd(XMM.MOVHLPS, fa(s,false), fb(s,false)));
        show("PADDB", 0, s, __simd(XMM.PADDB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PADDW", 0, s, __simd(XMM.PADDW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PADDD", 0, s, __simd(XMM.PADDD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PADDQ", 0, s, __simd(XMM.PADDQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBB", 0, s, __simd(XMM.PSUBB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBW", 0, s, __simd(XMM.PSUBW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBD", 0, s, __simd(XMM.PSUBD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBQ", 0, s, __simd(XMM.PSUBQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PADDSB", 0, s, __simd(XMM.PADDSB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PADDSW", 0, s, __simd(XMM.PADDSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PADDUSB", 0, s, __simd(XMM.PADDUSB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PADDUSW", 0, s, __simd(XMM.PADDUSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBSB", 0, s, __simd(XMM.PSUBSB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBSW", 0, s, __simd(XMM.PSUBSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBUSB", 0, s, __simd(XMM.PSUBUSB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSUBUSW", 0, s, __simd(XMM.PSUBUSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PAND", 0, s, __simd(XMM.PAND, cast(void16)IA[s], cast(void16)IB[s]));
        show("PANDN", 0, s, __simd(XMM.PANDN, cast(void16)IA[s], cast(void16)IB[s]));
        show("POR", 0, s, __simd(XMM.POR, cast(void16)IA[s], cast(void16)IB[s]));
        show("PXOR", 0, s, __simd(XMM.PXOR, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPEQB", 0, s, __simd(XMM.PCMPEQB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPEQW", 0, s, __simd(XMM.PCMPEQW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPEQD", 0, s, __simd(XMM.PCMPEQD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPEQQ", 0, s, __simd(XMM.PCMPEQQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPGTB", 0, s, __simd(XMM.PCMPGTB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPGTW", 0, s, __simd(XMM.PCMPGTW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPGTD", 0, s, __simd(XMM.PCMPGTD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PCMPGTQ", 0, s, __simd(XMM.PCMPGTQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMULLW", 0, s, __simd(XMM.PMULLW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMULLD", 0, s, __simd(XMM.PMULLD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMULHW", 0, s, __simd(XMM.PMULHW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMULHUW", 0, s, __simd(XMM.PMULHUW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMULHRSW", 0, s, __simd(XMM.PMULHRSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMULUDQ", 0, s, __simd(XMM.PMULUDQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMULDQ", 0, s, __simd(XMM.PMULDQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMADDWD", 0, s, __simd(XMM.PMADDWD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMADDUBSW", 0, s, __simd(XMM.PMADDUBSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSADBW", 0, s, __simd(XMM.PSADBW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PAVGB", 0, s, __simd(XMM.PAVGB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PAVGW", 0, s, __simd(XMM.PAVGW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMAXSB", 0, s, __simd(XMM.PMAXSB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMAXSW", 0, s, __simd(XMM.PMAXSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMAXSD", 0, s, __simd(XMM.PMAXSD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMAXUB", 0, s, __simd(XMM.PMAXUB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMAXUW", 0, s, __simd(XMM.PMAXUW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMAXUD", 0, s, __simd(XMM.PMAXUD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMINSB", 0, s, __simd(XMM.PMINSB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMINSW", 0, s, __simd(XMM.PMINSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMINSD", 0, s, __simd(XMM.PMINSD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMINUB", 0, s, __simd(XMM.PMINUB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMINUW", 0, s, __simd(XMM.PMINUW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PMINUD", 0, s, __simd(XMM.PMINUD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSIGNB", 0, s, __simd(XMM.PSIGNB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSIGNW", 0, s, __simd(XMM.PSIGNW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSIGND", 0, s, __simd(XMM.PSIGND, cast(void16)IA[s], cast(void16)IB[s]));
        show("PSHUFB", 0, s, __simd(XMM.PSHUFB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PHADDW", 0, s, __simd(XMM.PHADDW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PHADDD", 0, s, __simd(XMM.PHADDD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PHADDSW", 0, s, __simd(XMM.PHADDSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PHSUBW", 0, s, __simd(XMM.PHSUBW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PHSUBD", 0, s, __simd(XMM.PHSUBD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PHSUBSW", 0, s, __simd(XMM.PHSUBSW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKLBW", 0, s, __simd(XMM.PUNPCKLBW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKLWD", 0, s, __simd(XMM.PUNPCKLWD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKLDQ", 0, s, __simd(XMM.PUNPCKLDQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKLQDQ", 0, s, __simd(XMM.PUNPCKLQDQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKHBW", 0, s, __simd(XMM.PUNPCKHBW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKHWD", 0, s, __simd(XMM.PUNPCKHWD, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKHDQ", 0, s, __simd(XMM.PUNPCKHDQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PUNPCKHQDQ", 0, s, __simd(XMM.PUNPCKHQDQ, cast(void16)IA[s], cast(void16)IB[s]));
        show("PACKSSWB", 0, s, __simd(XMM.PACKSSWB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PACKSSDW", 0, s, __simd(XMM.PACKSSDW, cast(void16)IA[s], cast(void16)IB[s]));
        show("PACKUSWB", 0, s, __simd(XMM.PACKUSWB, cast(void16)IA[s], cast(void16)IB[s]));
        show("PACKUSDW", 0, s, __simd(XMM.PACKUSDW, cast(void16)IA[s], cast(void16)IB[s]));
        { ulong2 c = [0UL, 999UL]; show("PSLLWv", 0, s, __simd(XMM.PSLLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSLLWv", 3, s, __simd(XMM.PSLLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSLLWv", 17, s, __simd(XMM.PSLLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSLLWv", 70, s, __simd(XMM.PSLLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [0UL, 999UL]; show("PSLLDv", 0, s, __simd(XMM.PSLLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSLLDv", 3, s, __simd(XMM.PSLLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSLLDv", 17, s, __simd(XMM.PSLLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSLLDv", 70, s, __simd(XMM.PSLLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [0UL, 999UL]; show("PSLLQv", 0, s, __simd(XMM.PSLLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSLLQv", 3, s, __simd(XMM.PSLLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSLLQv", 17, s, __simd(XMM.PSLLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSLLQv", 70, s, __simd(XMM.PSLLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [0UL, 999UL]; show("PSRLWv", 0, s, __simd(XMM.PSRLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSRLWv", 3, s, __simd(XMM.PSRLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSRLWv", 17, s, __simd(XMM.PSRLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSRLWv", 70, s, __simd(XMM.PSRLW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [0UL, 999UL]; show("PSRLDv", 0, s, __simd(XMM.PSRLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSRLDv", 3, s, __simd(XMM.PSRLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSRLDv", 17, s, __simd(XMM.PSRLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSRLDv", 70, s, __simd(XMM.PSRLD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [0UL, 999UL]; show("PSRLQv", 0, s, __simd(XMM.PSRLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSRLQv", 3, s, __simd(XMM.PSRLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSRLQv", 17, s, __simd(XMM.PSRLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSRLQv", 70, s, __simd(XMM.PSRLQ, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [0UL, 999UL]; show("PSRAWv", 0, s, __simd(XMM.PSRAW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSRAWv", 3, s, __simd(XMM.PSRAW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSRAWv", 17, s, __simd(XMM.PSRAW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSRAWv", 70, s, __simd(XMM.PSRAW, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [0UL, 999UL]; show("PSRADv", 0, s, __simd(XMM.PSRAD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [3UL, 999UL]; show("PSRADv", 3, s, __simd(XMM.PSRAD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [17UL, 999UL]; show("PSRADv", 17, s, __simd(XMM.PSRAD, cast(void16)IA[s], cast(void16)c)); }
        { ulong2 c = [70UL, 999UL]; show("PSRADv", 70, s, __simd(XMM.PSRAD, cast(void16)IA[s], cast(void16)c)); }
        show("SQRTPS", 0, s, __simd(XMM.SQRTPS, fa(s,false)));
        show("SQRTPD", 0, s, __simd(XMM.SQRTPD, fa(s,true)));
        show("SQRTSS", -1, s, __simd(XMM.SQRTSS, fa(s,false)));
        show("SQRTSD", -2, s, __simd(XMM.SQRTSD, fa(s,true)));
        show("CVTPS2DQ", 0, s, __simd(XMM.CVTPS2DQ, fa(s,false)));
        show("CVTTPS2DQ", 0, s, __simd(XMM.CVTTPS2DQ, fa(s,false)));
        show("CVTPD2DQ", 0, s, __simd(XMM.CVTPD2DQ, fa(s,true)));
        show("CVTTPD2DQ", 0, s, __simd(XMM.CVTTPD2DQ, fa(s,true)));
        show("CVTPS2PD", 0, s, __simd(XMM.CVTPS2PD, fa(s,true)));
        show("CVTPD2PS", 0, s, __simd(XMM.CVTPD2PS, fa(s,true)));
        show("CVTSS2SD", -2, s, __simd(XMM.CVTSS2SD, fa(s,true)));
        show("CVTSD2SS", -1, s, __simd(XMM.CVTSD2SS, fa(s,true)));
        show("MOVDDUP", 0, s, __simd(XMM.MOVDDUP, fa(s,true)));
        show("MOVSLDUP", 0, s, __simd(XMM.MOVSLDUP, fa(s,false)));
        show("MOVSHDUP", 0, s, __simd(XMM.MOVSHDUP, fa(s,false)));
        show("LODUPS", 0, s, __simd(XMM.LODUPS, fa(s,false)));
        show("LODAPS", 0, s, __simd(XMM.LODAPS, fa(s,false)));
        show("LODUPD", 0, s, __simd(XMM.LODUPD, fa(s,true)));
        show("LODAPD", 0, s, __simd(XMM.LODAPD, fa(s,true)));
        show("PABSB", 0, s, __simd(XMM.PABSB, cast(void16)IA[s]));
        show("PABSW", 0, s, __simd(XMM.PABSW, cast(void16)IA[s]));
        show("PABSD", 0, s, __simd(XMM.PABSD, cast(void16)IA[s]));
        show("CVTDQ2PS", 0, s, __simd(XMM.CVTDQ2PS, cast(void16)IA[s]));
        show("CVTDQ2PD", 0, s, __simd(XMM.CVTDQ2PD, cast(void16)IA[s]));
        show("PMOVSXBW", 0, s, __simd(XMM.PMOVSXBW, cast(void16)IA[s]));
        show("PMOVSXBD", 0, s, __simd(XMM.PMOVSXBD, cast(void16)IA[s]));
        show("PMOVSXBQ", 0, s, __simd(XMM.PMOVSXBQ, cast(void16)IA[s]));
        show("PMOVSXWD", 0, s, __simd(XMM.PMOVSXWD, cast(void16)IA[s]));
        show("PMOVSXWQ", 0, s, __simd(XMM.PMOVSXWQ, cast(void16)IA[s]));
        show("PMOVSXDQ", 0, s, __simd(XMM.PMOVSXDQ, cast(void16)IA[s]));
        show("PMOVZXBW", 0, s, __simd(XMM.PMOVZXBW, cast(void16)IA[s]));
        show("PMOVZXBD", 0, s, __simd(XMM.PMOVZXBD, cast(void16)IA[s]));
        show("PMOVZXBQ", 0, s, __simd(XMM.PMOVZXBQ, cast(void16)IA[s]));
        show("PMOVZXWD", 0, s, __simd(XMM.PMOVZXWD, cast(void16)IA[s]));
        show("PMOVZXWQ", 0, s, __simd(XMM.PMOVZXWQ, cast(void16)IA[s]));
        show("PMOVZXDQ", 0, s, __simd(XMM.PMOVZXDQ, cast(void16)IA[s]));
        show("LODDQU", 0, s, __simd(XMM.LODDQU, cast(void16)IA[s]));
        show("LODDQA", 0, s, __simd(XMM.LODDQA, cast(void16)IA[s]));
        show("SHUFPS", 0, s, __simd(XMM.SHUFPS, fa(s,false), fb(s,false), 0));
        show("SHUFPS", 27, s, __simd(XMM.SHUFPS, fa(s,false), fb(s,false), 27));
        show("SHUFPS", 78, s, __simd(XMM.SHUFPS, fa(s,false), fb(s,false), 78));
        show("SHUFPS", 228, s, __simd(XMM.SHUFPS, fa(s,false), fb(s,false), 228));
        show("SHUFPS", 165, s, __simd(XMM.SHUFPS, fa(s,false), fb(s,false), 165));
        show("SHUFPD", 0, s, __simd(XMM.SHUFPD, fa(s,true), fb(s,true), 0));
        show("SHUFPD", 1, s, __simd(XMM.SHUFPD, fa(s,true), fb(s,true), 1));
        show("SHUFPD", 2, s, __simd(XMM.SHUFPD, fa(s,true), fb(s,true), 2));
        show("SHUFPD", 3, s, __simd(XMM.SHUFPD, fa(s,true), fb(s,true), 3));
        show("BLENDPS", 0, s, __simd(XMM.BLENDPS, fa(s,false), fb(s,false), 0));
        show("BLENDPS", 5, s, __simd(XMM.BLENDPS, fa(s,false), fb(s,false), 5));
        show("BLENDPS", 10, s, __simd(XMM.BLENDPS, fa(s,false), fb(s,false), 10));
        show("BLENDPS", 15, s, __simd(XMM.BLENDPS, fa(s,false), fb(s,false), 15));
        show("BLENDPD", 0, s, __simd(XMM.BLENDPD, fa(s,true), fb(s,true), 0));
        show("BLENDPD", 1, s, __simd(XMM.BLENDPD, fa(s,true), fb(s,true), 1));
        show("BLENDPD", 2, s, __simd(XMM.BLENDPD, fa(s,true), fb(s,true), 2));
        show("BLENDPD", 3, s, __simd(XMM.BLENDPD, fa(s,true), fb(s,true), 3));
        show("CMPPS", 0, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 0));
        show("CMPPS", 1, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 1));
        show("CMPPS", 2, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 2));
        show("CMPPS", 3, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 3));
        show("CMPPS", 4, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 4));
        show("CMPPS", 5, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 5));
        show("CMPPS", 6, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 6));
        show("CMPPS", 7, s, __simd(XMM.CMPPS, fa(s,false), fb(s,false), 7));
        show("CMPPD", 0, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 0));
        show("CMPPD", 1, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 1));
        show("CMPPD", 2, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 2));
        show("CMPPD", 3, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 3));
        show("CMPPD", 4, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 4));
        show("CMPPD", 5, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 5));
        show("CMPPD", 6, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 6));
        show("CMPPD", 7, s, __simd(XMM.CMPPD, fa(s,true), fb(s,true), 7));
        show("CMPSS", 0, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 0));
        show("CMPSS", 1, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 1));
        show("CMPSS", 2, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 2));
        show("CMPSS", 3, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 3));
        show("CMPSS", 4, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 4));
        show("CMPSS", 5, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 5));
        show("CMPSS", 6, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 6));
        show("CMPSS", 7, s, __simd(XMM.CMPSS, fa(s,false), fb(s,false), 7));
        show("CMPSD", 0, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 0));
        show("CMPSD", 1, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 1));
        show("CMPSD", 2, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 2));
        show("CMPSD", 3, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 3));
        show("CMPSD", 4, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 4));
        show("CMPSD", 5, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 5));
        show("CMPSD", 6, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 6));
        show("CMPSD", 7, s, __simd(XMM.CMPSD, fa(s,true), fb(s,true), 7));
        show("DPPS", 255, s, __simd(XMM.DPPS, fa(s,false), fb(s,false), 255));
        show("DPPS", 113, s, __simd(XMM.DPPS, fa(s,false), fb(s,false), 113));
        show("DPPS", 241, s, __simd(XMM.DPPS, fa(s,false), fb(s,false), 241));
        show("DPPS", 60, s, __simd(XMM.DPPS, fa(s,false), fb(s,false), 60));
        show("DPPD", 51, s, __simd(XMM.DPPD, fa(s,true), fb(s,true), 51));
        show("DPPD", 49, s, __simd(XMM.DPPD, fa(s,true), fb(s,true), 49));
        show("DPPD", 18, s, __simd(XMM.DPPD, fa(s,true), fb(s,true), 18));
        show("ROUNDPS", 0, s, __simd(XMM.ROUNDPS, fa(s,false), fb(s,false), 0));
        show("ROUNDPS", 1, s, __simd(XMM.ROUNDPS, fa(s,false), fb(s,false), 1));
        show("ROUNDPS", 2, s, __simd(XMM.ROUNDPS, fa(s,false), fb(s,false), 2));
        show("ROUNDPS", 3, s, __simd(XMM.ROUNDPS, fa(s,false), fb(s,false), 3));
        show("ROUNDPD", 0, s, __simd(XMM.ROUNDPD, fa(s,true), fb(s,true), 0));
        show("ROUNDPD", 1, s, __simd(XMM.ROUNDPD, fa(s,true), fb(s,true), 1));
        show("ROUNDPD", 2, s, __simd(XMM.ROUNDPD, fa(s,true), fb(s,true), 2));
        show("ROUNDPD", 3, s, __simd(XMM.ROUNDPD, fa(s,true), fb(s,true), 3));
        show("ROUNDSS", 0, s, __simd(XMM.ROUNDSS, fa(s,false), fb(s,false), 0));
        show("ROUNDSS", 1, s, __simd(XMM.ROUNDSS, fa(s,false), fb(s,false), 1));
        show("ROUNDSS", 2, s, __simd(XMM.ROUNDSS, fa(s,false), fb(s,false), 2));
        show("ROUNDSS", 3, s, __simd(XMM.ROUNDSS, fa(s,false), fb(s,false), 3));
        show("ROUNDSD", 0, s, __simd(XMM.ROUNDSD, fa(s,true), fb(s,true), 0));
        show("ROUNDSD", 1, s, __simd(XMM.ROUNDSD, fa(s,true), fb(s,true), 1));
        show("ROUNDSD", 2, s, __simd(XMM.ROUNDSD, fa(s,true), fb(s,true), 2));
        show("ROUNDSD", 3, s, __simd(XMM.ROUNDSD, fa(s,true), fb(s,true), 3));
        show("INSERTPS", 0, s, __simd(XMM.INSERTPS, fa(s,false), fb(s,false), 0));
        show("INSERTPS", 16, s, __simd(XMM.INSERTPS, fa(s,false), fb(s,false), 16));
        show("INSERTPS", 78, s, __simd(XMM.INSERTPS, fa(s,false), fb(s,false), 78));
        show("INSERTPS", 147, s, __simd(XMM.INSERTPS, fa(s,false), fb(s,false), 147));
        show("INSERTPS", 197, s, __simd(XMM.INSERTPS, fa(s,false), fb(s,false), 197));
        show("INSERTPS", 15, s, __simd(XMM.INSERTPS, fa(s,false), fb(s,false), 15));
        show("PSHUFD", 0, s, __simd(XMM.PSHUFD, cast(void16)IA[s], cast(void16)IB[s], 0));
        show("PSHUFD", 27, s, __simd(XMM.PSHUFD, cast(void16)IA[s], cast(void16)IB[s], 27));
        show("PSHUFD", 78, s, __simd(XMM.PSHUFD, cast(void16)IA[s], cast(void16)IB[s], 78));
        show("PSHUFD", 228, s, __simd(XMM.PSHUFD, cast(void16)IA[s], cast(void16)IB[s], 228));
        show("PSHUFLW", 27, s, __simd(XMM.PSHUFLW, cast(void16)IA[s], cast(void16)IB[s], 27));
        show("PSHUFLW", 228, s, __simd(XMM.PSHUFLW, cast(void16)IA[s], cast(void16)IB[s], 228));
        show("PSHUFLW", 85, s, __simd(XMM.PSHUFLW, cast(void16)IA[s], cast(void16)IB[s], 85));
        show("PSHUFHW", 27, s, __simd(XMM.PSHUFHW, cast(void16)IA[s], cast(void16)IB[s], 27));
        show("PSHUFHW", 228, s, __simd(XMM.PSHUFHW, cast(void16)IA[s], cast(void16)IB[s], 228));
        show("PSHUFHW", 85, s, __simd(XMM.PSHUFHW, cast(void16)IA[s], cast(void16)IB[s], 85));
        show("PALIGNR", 0, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 0));
        show("PALIGNR", 1, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 1));
        show("PALIGNR", 4, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 4));
        show("PALIGNR", 8, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 8));
        show("PALIGNR", 15, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 15));
        show("PALIGNR", 16, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 16));
        show("PALIGNR", 20, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 20));
        show("PALIGNR", 32, s, __simd(XMM.PALIGNR, cast(void16)IA[s], cast(void16)IB[s], 32));
        show("PBLENDW", 0, s, __simd(XMM.PBLENDW, cast(void16)IA[s], cast(void16)IB[s], 0));
        show("PBLENDW", 15, s, __simd(XMM.PBLENDW, cast(void16)IA[s], cast(void16)IB[s], 15));
        show("PBLENDW", 165, s, __simd(XMM.PBLENDW, cast(void16)IA[s], cast(void16)IB[s], 165));
        show("PBLENDW", 255, s, __simd(XMM.PBLENDW, cast(void16)IA[s], cast(void16)IB[s], 255));
        show("PSLLWi", 0, s, __simd_ib(XMM.PSLLW, cast(void16)IA[s], 0));
        show("PSLLWi", 1, s, __simd_ib(XMM.PSLLW, cast(void16)IA[s], 1));
        show("PSLLWi", 15, s, __simd_ib(XMM.PSLLW, cast(void16)IA[s], 15));
        show("PSLLWi", 16, s, __simd_ib(XMM.PSLLW, cast(void16)IA[s], 16));
        show("PSLLDi", 0, s, __simd_ib(XMM.PSLLD, cast(void16)IA[s], 0));
        show("PSLLDi", 3, s, __simd_ib(XMM.PSLLD, cast(void16)IA[s], 3));
        show("PSLLDi", 31, s, __simd_ib(XMM.PSLLD, cast(void16)IA[s], 31));
        show("PSLLDi", 32, s, __simd_ib(XMM.PSLLD, cast(void16)IA[s], 32));
        show("PSLLQi", 0, s, __simd_ib(XMM.PSLLQ, cast(void16)IA[s], 0));
        show("PSLLQi", 5, s, __simd_ib(XMM.PSLLQ, cast(void16)IA[s], 5));
        show("PSLLQi", 63, s, __simd_ib(XMM.PSLLQ, cast(void16)IA[s], 63));
        show("PSLLQi", 64, s, __simd_ib(XMM.PSLLQ, cast(void16)IA[s], 64));
        show("PSRLWi", 0, s, __simd_ib(XMM.PSRLW, cast(void16)IA[s], 0));
        show("PSRLWi", 1, s, __simd_ib(XMM.PSRLW, cast(void16)IA[s], 1));
        show("PSRLWi", 15, s, __simd_ib(XMM.PSRLW, cast(void16)IA[s], 15));
        show("PSRLWi", 16, s, __simd_ib(XMM.PSRLW, cast(void16)IA[s], 16));
        show("PSRLDi", 0, s, __simd_ib(XMM.PSRLD, cast(void16)IA[s], 0));
        show("PSRLDi", 3, s, __simd_ib(XMM.PSRLD, cast(void16)IA[s], 3));
        show("PSRLDi", 31, s, __simd_ib(XMM.PSRLD, cast(void16)IA[s], 31));
        show("PSRLDi", 32, s, __simd_ib(XMM.PSRLD, cast(void16)IA[s], 32));
        show("PSRLQi", 0, s, __simd_ib(XMM.PSRLQ, cast(void16)IA[s], 0));
        show("PSRLQi", 5, s, __simd_ib(XMM.PSRLQ, cast(void16)IA[s], 5));
        show("PSRLQi", 63, s, __simd_ib(XMM.PSRLQ, cast(void16)IA[s], 63));
        show("PSRLQi", 64, s, __simd_ib(XMM.PSRLQ, cast(void16)IA[s], 64));
        show("PSRAWi", 0, s, __simd_ib(XMM.PSRAW, cast(void16)IA[s], 0));
        show("PSRAWi", 1, s, __simd_ib(XMM.PSRAW, cast(void16)IA[s], 1));
        show("PSRAWi", 15, s, __simd_ib(XMM.PSRAW, cast(void16)IA[s], 15));
        show("PSRAWi", 16, s, __simd_ib(XMM.PSRAW, cast(void16)IA[s], 16));
        show("PSRADi", 0, s, __simd_ib(XMM.PSRAD, cast(void16)IA[s], 0));
        show("PSRADi", 3, s, __simd_ib(XMM.PSRAD, cast(void16)IA[s], 3));
        show("PSRADi", 31, s, __simd_ib(XMM.PSRAD, cast(void16)IA[s], 31));
        show("PSRADi", 32, s, __simd_ib(XMM.PSRAD, cast(void16)IA[s], 32));
        show("PSLLDQi", 0, s, __simd_ib(XMM.PSLLDQ, cast(void16)IA[s], 0));
        show("PSLLDQi", 1, s, __simd_ib(XMM.PSLLDQ, cast(void16)IA[s], 1));
        show("PSLLDQi", 7, s, __simd_ib(XMM.PSLLDQ, cast(void16)IA[s], 7));
        show("PSLLDQi", 15, s, __simd_ib(XMM.PSLLDQ, cast(void16)IA[s], 15));
        show("PSLLDQi", 16, s, __simd_ib(XMM.PSLLDQ, cast(void16)IA[s], 16));
        show("PSRLDQi", 0, s, __simd_ib(XMM.PSRLDQ, cast(void16)IA[s], 0));
        show("PSRLDQi", 1, s, __simd_ib(XMM.PSRLDQ, cast(void16)IA[s], 1));
        show("PSRLDQi", 7, s, __simd_ib(XMM.PSRLDQ, cast(void16)IA[s], 7));
        show("PSRLDQi", 15, s, __simd_ib(XMM.PSRLDQ, cast(void16)IA[s], 15));
        show("PSRLDQi", 16, s, __simd_ib(XMM.PSRLDQ, cast(void16)IA[s], 16));
        show("LODSS", 0, s, __simd(XMM.LODSS, FA[s].array[1]));
        show("LODSD", 0, s, __simd(XMM.LODSD, DA[s].array[1]));
        { void16 r = cast(void16)IB[s]; __simd_sto(XMM.STOUPS, r, cast(void16)IA[s]); show("STOUPS", 0, s, r); }
        { float f; __simd_sto(XMM.STOSS, f, fa(s,false)); show("STOSS", 0, s, __simd(XMM.LODSS, f)); }
        { double d; __simd_sto(XMM.STOSD, d, fa(s,true)); show("STOSD", 0, s, __simd(XMM.LODSD, d)); }
    }
    return failures;
}

extern(C) int main()
{
    int f = testOps();
    f += testOpcodes();
    if (next != expected.length)
    {
        printf("ran %d of %d opcode tests\n", cast(int)next, cast(int)expected.length);
        ++f;
    }
    if (f)
        printf("FAILED %d\n", f);
    return f != 0;
}

version (D_BetterC)
{
    // betterC: the druntime array fills the compiler calls
    extern(C) float* _memsetFloat(float* p, float value, size_t count) { foreach (i; 0 .. count) p[i] = value; return p; }
    extern(C) double* _memsetDouble(double* p, double value, size_t count) { foreach (i; 0 .. count) p[i] = value; return p; }
    extern(C) void16* _memsetSIMD(void16* p, void16 value, size_t count) { foreach (i; 0 .. count) p[i] = value; return p; }
}

__gshared immutable E[] expected = [
    E("ADDPS", 0, 0, 0xbfe0000040b00000, 0x501502f9c0900000),
    E("ADDPD", 0, 0, 0x4016000000000000, 0xbffc000000000000),
    E("ADDSS", 0, 0, 0xc010000040b00000, 0x501502f940400000),
    E("ADDSD", 0, 0, 0x4016000000000000, 0xc002000000000000),
    E("SUBPS", 0, 0, 0xc0300000c0200000, 0x501502f941280000),
    E("SUBPD", 0, 0, 0xc004000000000000, 0xc006000000000000),
    E("SUBSS", 0, 0, 0xc0100000c0200000, 0x501502f940400000),
    E("SUBSD", 0, 0, 0xc004000000000000, 0xc002000000000000),
    E("MULPS", 0, 0, 0xbf90000040c00000, 0x50df8476c1b40000),
    E("MULPD", 0, 0, 0x4018000000000000, 0xbff2000000000000),
    E("MULSS", 0, 0, 0xc010000040c00000, 0x501502f940400000),
    E("MULSD", 0, 0, 0x4018000000000000, 0xc002000000000000),
    E("DIVPS", 0, 0, 0xc09000003ec00000, 0x4f46aea1becccccd),
    E("DIVPD", 0, 0, 0x3fd8000000000000, 0xc012000000000000),
    E("DIVSS", 0, 0, 0xc01000003ec00000, 0x501502f940400000),
    E("DIVSD", 0, 0, 0x3fd8000000000000, 0xc002000000000000),
    E("MAXPS", 0, 0, 0x3f00000040800000, 0x501502f940400000),
    E("MAXPD", 0, 0, 0x4010000000000000, 0x3fe0000000000000),
    E("MAXSS", 0, 0, 0xc010000040800000, 0x501502f940400000),
    E("MAXSD", 0, 0, 0x4010000000000000, 0xc002000000000000),
    E("MINPS", 0, 0, 0xc01000003fc00000, 0x40400000c0f00000),
    E("MINPD", 0, 0, 0x3ff8000000000000, 0xc002000000000000),
    E("MINSS", 0, 0, 0xc01000003fc00000, 0x501502f940400000),
    E("MINSD", 0, 0, 0x3ff8000000000000, 0xc002000000000000),
    E("ADDSUBPS", 0, 0, 0xbfe00000c0200000, 0x501502f941280000),
    E("ADDSUBPD", 0, 0, 0xc004000000000000, 0xbffc000000000000),
    E("HADDPS", 0, 0, 0x501502f9bf400000, 0xc090000040900000),
    E("HADDPD", 0, 0, 0xbfe8000000000000, 0x4012000000000000),
    E("HSUBPS", 0, 0, 0xd01502f940700000, 0xc128000040600000),
    E("HSUBPD", 0, 0, 0x400e000000000000, 0x400c000000000000),
    E("ANDPS", 0, 0, 0x0000000000800000, 0x4000000040400000),
    E("ANDPD", 0, 0, 0x0010000000000000, 0x0000000000000000),
    E("ANDNPS", 0, 0, 0x3f00000040000000, 0x0040000080b00000),
    E("ANDNPD", 0, 0, 0x4000000000000000, 0x3fe0000000000000),
    E("ORPS", 0, 0, 0xff1000007fc00000, 0x505502f9c0f00000),
    E("ORPD", 0, 0, 0x7ff8000000000000, 0xffe2000000000000),
    E("XORPS", 0, 0, 0xff1000007f400000, 0x105502f980b00000),
    E("XORPD", 0, 0, 0x7fe8000000000000, 0xffe2000000000000),
    E("UNPCKLPS", 0, 0, 0x408000003fc00000, 0x3f000000c0100000),
    E("UNPCKLPD", 0, 0, 0x3ff8000000000000, 0x4010000000000000),
    E("UNPCKHPS", 0, 0, 0xc0f0000040400000, 0x40400000501502f9),
    E("UNPCKHPD", 0, 0, 0xc002000000000000, 0x3fe0000000000000),
    E("MOVLHPS", 0, 0, 0xc01000003fc00000, 0x3f00000040800000),
    E("MOVHLPS", 0, 0, 0x40400000c0f00000, 0x501502f940400000),
    E("PADDB", 0, 0, 0x837dc7bf77cc0fe0, 0x711f60210f180de5),
    E("PADDW", 0, 0, 0x837dc8bf77cc0fe0, 0x711f602110180de5),
    E("PADDD", 0, 0, 0x837dc8bf77cd0fe0, 0x7120602110190de5),
    E("PADDQ", 0, 0, 0x837dc8bf77cd0fe0, 0x7120602210190de5),
    E("PSUBB", 0, 0, 0xa3bf91f5c372bbd8, 0xe51bf8194fe6ed0d),
    E("PSUBW", 0, 0, 0xa2bf90f5c272bbd8, 0xe51bf8194fe6ed0d),
    E("PSUBD", 0, 0, 0xa2bf90f5c271bbd8, 0xe51af8194fe6ed0d),
    E("PSUBQ", 0, 0, 0xa2bf90f4c271bbd8, 0xe51af8194fe6ed0d),
    E("PADDSB", 0, 0, 0x7f7dc7bf77cc0fe0, 0x711f80210f180d7f),
    E("PADDSW", 0, 0, 0x7fffc8bf77cc0fe0, 0x711f800010180de5),
    E("PADDUSB", 0, 0, 0x837dc7ff77ccffe0, 0x711fff21ffffffe5),
    E("PADDUSW", 0, 0, 0x837dc8bf77ccffff, 0x711fffffffffffff),
    E("PSUBSB", 0, 0, 0xa3bf91f5c3727fd8, 0xe51bf81980e6ed0d),
    E("PSUBSW", 0, 0, 0xa2bf90f5c2727fff, 0xe51bf8198000ed0d),
    E("PSUBUSB", 0, 0, 0x00009100000000d8, 0x001b00194fe6ed0d),
    E("PSUBUSW", 0, 0, 0x000090f500000000, 0x000000004fe6ed0d),
    E("PAND", 0, 0, 0x101e08c0180d2004, 0x0200a40420191068),
    E("PANDN", 0, 0, 0x6041132542a08a00, 0x4402100040000004),
    E("POR", 0, 0, 0x735fbfff5fbfefdc, 0x6f1fbc1deffffd7d),
    E("PXOR", 0, 0, 0x6341b73f47b2cfd8, 0x6d1f1819cfe6ed15),
    E("PCMPEQB", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQW", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQD", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQQ", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("PCMPGTB", 0, 0, 0x0000000000ffff00, 0x00ff00ff000000ff),
    E("PCMPGTW", 0, 0, 0x000000000000ffff, 0x0000000000000000),
    E("PCMPGTD", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("PCMPGTQ", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("PMULLW", 0, 0, 0x38229d0293f3af70, 0x443a1474cfe77f0c),
    E("PMULLD", 0, 0, 0xdb919d027bcdaf70, 0xcfb5147460a77f0c),
    E("PMULHW", 0, 0, 0x0864f6f00a50ddc9, 0x0bca18e6e1f7ffd6),
    E("PMULHUW", 0, 0, 0x086412d50a5043a5, 0x0bca790742101042),
    E("PMULHRSW", 0, 0, 0x10c8ede114a1bb93, 0x179531ccc3f0ffad),
    E("PMULUDQ", 0, 0, 0x0a50cb5e7bcdaf70, 0x42113a5760a77f0c),
    E("PMULDQ", 0, 0, 0x0a50cb5e7bcdaf70, 0xe1f829eb60a77f0c),
    E("PMADDWD", 0, 0, 0xff54d524e81a4363, 0x24b058aee1ce4ef3),
    E("PMADDUBSW", 0, 0, 0x1372fb260025e182, 0x0bfccd645a8742dc),
    E("PSADBW", 0, 0, 0x0000000000000322, 0x0000000000000286),
    E("PAVGB", 0, 0, 0x423f64e03c668870, 0x3910b011888c8773),
    E("PAVGW", 0, 0, 0x41bf64603be687f0, 0x3890b011880c86f3),
    E("PMAXSB", 0, 0, 0x705f1be55a1f6504, 0x461db41d60191079),
    E("PMAXSW", 0, 0, 0x705f1be55aad65dc, 0x4602b4046019106c),
    E("PMAXSD", 0, 0, 0x705f1be55aadaa04, 0x4602b4046019106c),
    E("PMAXUB", 0, 0, 0x705face55aadaadc, 0x461db41daffffd79),
    E("PMAXUW", 0, 0, 0x705facda5aadaa04, 0x4602b404affffd79),
    E("PMAXUD", 0, 0, 0x705f1be55aadaa04, 0x4602b404affffd79),
    E("PMINSB", 0, 0, 0x131eacda1dadaadc, 0x2b02ac04affffd6c),
    E("PMINSW", 0, 0, 0x131eacda1d1faa04, 0x2b1dac1daffffd79),
    E("PMINSD", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PMINUB", 0, 0, 0x131e1bda1d1f6504, 0x2b02ac046019106c),
    E("PMINUW", 0, 0, 0x131e1be51d1f65dc, 0x2b1dac1d6019106c),
    E("PMINUD", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1d6019106c),
    E("PSIGNB", 0, 0, 0x131eac261de19bdc, 0x2b1d541daffffd79),
    E("PSIGNW", 0, 0, 0x131eacda1d1f9a24, 0x2b1d53e3affffd79),
    E("PSIGND", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSHUFB", 0, 0, 0xdc2baf00ff0000da, 0x1e1f00dadcfddc1d),
    E("PHADDW", 0, 0, 0xd73aad78bff882fb, 0xfa0670858c4404b1),
    E("PHADDD", 0, 0, 0xdb1da996303e12b6, 0xa61bc470cb0cc5e9),
    E("PHADDSW", 0, 0, 0xd73aad78bff87fff, 0xfa0670857fff04b1),
    E("PHSUBW", 0, 0, 0x81004d7a99bc48bd, 0x6e02b053ab864f57),
    E("PHSUBD", 0, 0, 0x84e2515c0a00b902, 0x1a165c68ea4e8e1f),
    E("PHSUBSW", 0, 0, 0x81004d7a99bc48bd, 0x8000b053ab868000),
    E("PUNPCKLBW", 0, 0, 0x5a1dad1faa6504dc, 0x70135f1e1bace5da),
    E("PUNPCKLWD", 0, 0, 0x5aad1d1faa0465dc, 0x705f131e1be5acda),
    E("PUNPCKLDQ", 0, 0, 0x5aadaa041d1f65dc, 0x705f1be5131eacda),
    E("PUNPCKLQDQ", 0, 0, 0x131eacda1d1f65dc, 0x705f1be55aadaa04),
    E("PUNPCKHBW", 0, 0, 0x60af19ff10fd6c79, 0x462b021db4ac041d),
    E("PUNPCKHWD", 0, 0, 0x6019afff106cfd79, 0x46022b1db404ac1d),
    E("PUNPCKHDQ", 0, 0, 0x6019106caffffd79, 0x4602b4042b1dac1d),
    E("PUNPCKHQDQ", 0, 0, 0x2b1dac1daffffd79, 0x4602b4046019106c),
    E("PACKSSWB", 0, 0, 0x7f8080807f807f7f, 0x7f807f7f7f7f7f80),
    E("PACKSSDW", 0, 0, 0x7fff80007fff7fff, 0x7fff7fff7fff7fff),
    E("PACKUSWB", 0, 0, 0xff000000ff00ffff, 0xff00ffffffffff00),
    E("PACKUSDW", 0, 0, 0xffff0000ffffffff, 0xffffffffffffffff),
    E("PSLLWv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSLLWv", 3, 0, 0x98f066d0e8f82ee0, 0x58e860e87ff8ebc8),
    E("PSLLWv", 17, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSLLWv", 70, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSLLDv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSLLDv", 3, 0, 0x98f566d0e8fb2ee0, 0x58ed60e87fffebc8),
    E("PSLLDv", 17, 0, 0x59b40000cbb80000, 0x583a0000faf20000),
    E("PSLLDv", 70, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSLLQv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSLLQv", 3, 0, 0x98f566d0e8fb2ee0, 0x58ed60ed7fffebc8),
    E("PSLLQv", 17, 0, 0x59b43a3ecbb80000, 0x583b5ffffaf20000),
    E("PSLLQv", 70, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRLWv", 3, 0, 0x0263159b03a30cbb, 0x0563158315ff1faf),
    E("PSRLWv", 17, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWv", 70, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRLDv", 3, 0, 0x0263d59b03a3ecbb, 0x0563b58315ffffaf),
    E("PSRLDv", 17, 0, 0x0000098f00000e8f, 0x0000158e000057ff),
    E("PSRLDv", 70, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLQv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRLQv", 3, 0, 0x0263d59b43a3ecbb, 0x0563b583b5ffffaf),
    E("PSRLQv", 17, 0, 0x0000098f566d0e8f, 0x0000158ed60ed7ff),
    E("PSRLQv", 70, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRAWv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRAWv", 3, 0, 0x0263f59b03a30cbb, 0x0563f583f5ffffaf),
    E("PSRAWv", 17, 0, 0x0000ffff00000000, 0x0000ffffffffffff),
    E("PSRAWv", 70, 0, 0x0000ffff00000000, 0x0000ffffffffffff),
    E("PSRADv", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRADv", 3, 0, 0x0263d59b03a3ecbb, 0x0563b583f5ffffaf),
    E("PSRADv", 17, 0, 0x0000098f00000e8f, 0x0000158effffd7ff),
    E("PSRADv", 70, 0, 0x0000000000000000, 0x00000000ffffffff),
    E("SQRTPS", 0, 0, 0xffc000003f9cc471, 0x47c350003fddb3d7, true),
    E("SQRTPD", 0, 0, 0x3ff3988e1409212e, 0xfff8000000000000, true),
    E("SQRTSS", -1, 0, 0x000000003f9cc471, 0x0000000000000000),
    E("SQRTSD", -2, 0, 0x3ff3988e1409212e, 0x0000000000000000),
    E("CVTPS2DQ", 0, 0, 0xfffffffe00000002, 0x8000000000000003, true),
    E("CVTTPS2DQ", 0, 0, 0xfffffffe00000001, 0x8000000000000003, true),
    E("CVTPD2DQ", 0, 0, 0xfffffffe00000002, 0x0000000000000000),
    E("CVTTPD2DQ", 0, 0, 0xfffffffe00000001, 0x0000000000000000),
    E("CVTPS2PD", 0, 0, 0x0000000000000000, 0x3fff000000000000),
    E("CVTPD2PS", 0, 0, 0xc01000003fc00000, 0x0000000000000000),
    E("CVTSS2SD", -2, 0, 0x0000000000000000, 0x0000000000000000),
    E("CVTSD2SS", -1, 0, 0x000000003fc00000, 0x0000000000000000),
    E("MOVDDUP", 0, 0, 0x3ff8000000000000, 0x3ff8000000000000),
    E("MOVSLDUP", 0, 0, 0x3fc000003fc00000, 0x4040000040400000),
    E("MOVSHDUP", 0, 0, 0xc0100000c0100000, 0x501502f9501502f9),
    E("LODUPS", 0, 0, 0xc01000003fc00000, 0x501502f940400000),
    E("LODAPS", 0, 0, 0xc01000003fc00000, 0x501502f940400000),
    E("LODUPD", 0, 0, 0x3ff8000000000000, 0xc002000000000000),
    E("LODAPD", 0, 0, 0x3ff8000000000000, 0xc002000000000000),
    E("PABSB", 0, 0, 0x131e54261d1f6524, 0x2b1d541d51010379),
    E("PABSW", 0, 0, 0x131e53261d1f65dc, 0x2b1d53e350010287),
    E("PABSD", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1d50000287),
    E("CVTDQ2PS", 0, 0, 0x4d98f5674de8fb2f, 0x4e2c76b0cea00005),
    E("CVTDQ2PD", 0, 0, 0x41bd1f65dc000000, 0x41b31eacda000000),
    E("PMOVSXBW", 0, 0, 0x001d001f0065ffdc, 0x0013001effacffda),
    E("PMOVSXBD", 0, 0, 0x00000065ffffffdc, 0x0000001d0000001f),
    E("PMOVSXBQ", 0, 0, 0xffffffffffffffdc, 0x0000000000000065),
    E("PMOVSXWD", 0, 0, 0x00001d1f000065dc, 0x0000131effffacda),
    E("PMOVSXWQ", 0, 0, 0x00000000000065dc, 0x0000000000001d1f),
    E("PMOVSXDQ", 0, 0, 0x000000001d1f65dc, 0x00000000131eacda),
    E("PMOVZXBW", 0, 0, 0x001d001f006500dc, 0x0013001e00ac00da),
    E("PMOVZXBD", 0, 0, 0x00000065000000dc, 0x0000001d0000001f),
    E("PMOVZXBQ", 0, 0, 0x00000000000000dc, 0x0000000000000065),
    E("PMOVZXWD", 0, 0, 0x00001d1f000065dc, 0x0000131e0000acda),
    E("PMOVZXWQ", 0, 0, 0x00000000000065dc, 0x0000000000001d1f),
    E("PMOVZXDQ", 0, 0, 0x000000001d1f65dc, 0x00000000131eacda),
    E("LODDQU", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("LODDQA", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("SHUFPS", 0, 0, 0x3fc000003fc00000, 0x4080000040800000),
    E("SHUFPS", 27, 0, 0x40400000501502f9, 0x408000003f000000),
    E("SHUFPS", 78, 0, 0x501502f940400000, 0x3f00000040800000),
    E("SHUFPS", 228, 0, 0xc01000003fc00000, 0x40400000c0f00000),
    E("SHUFPS", 165, 0, 0xc0100000c0100000, 0xc0f00000c0f00000),
    E("SHUFPD", 0, 0, 0x3ff8000000000000, 0x4010000000000000),
    E("SHUFPD", 1, 0, 0xc002000000000000, 0x4010000000000000),
    E("SHUFPD", 2, 0, 0x3ff8000000000000, 0x3fe0000000000000),
    E("SHUFPD", 3, 0, 0xc002000000000000, 0x3fe0000000000000),
    E("BLENDPS", 0, 0, 0xc01000003fc00000, 0x501502f940400000),
    E("BLENDPS", 5, 0, 0xc010000040800000, 0x501502f9c0f00000),
    E("BLENDPS", 10, 0, 0x3f0000003fc00000, 0x4040000040400000),
    E("BLENDPS", 15, 0, 0x3f00000040800000, 0x40400000c0f00000),
    E("BLENDPD", 0, 0, 0x3ff8000000000000, 0xc002000000000000),
    E("BLENDPD", 1, 0, 0x4010000000000000, 0xc002000000000000),
    E("BLENDPD", 2, 0, 0x3ff8000000000000, 0x3fe0000000000000),
    E("BLENDPD", 3, 0, 0x4010000000000000, 0x3fe0000000000000),
    E("CMPPS", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("CMPPS", 1, 0, 0xffffffffffffffff, 0x0000000000000000),
    E("CMPPS", 2, 0, 0xffffffffffffffff, 0x0000000000000000),
    E("CMPPS", 3, 0, 0x0000000000000000, 0x0000000000000000),
    E("CMPPS", 4, 0, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPS", 5, 0, 0x0000000000000000, 0xffffffffffffffff),
    E("CMPPS", 6, 0, 0x0000000000000000, 0xffffffffffffffff),
    E("CMPPS", 7, 0, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 0, 0, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 1, 0, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 2, 0, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 3, 0, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 4, 0, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 5, 0, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 6, 0, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 7, 0, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPSS", 0, 0, 0xc010000000000000, 0x501502f940400000),
    E("CMPSS", 1, 0, 0xc0100000ffffffff, 0x501502f940400000),
    E("CMPSS", 2, 0, 0xc0100000ffffffff, 0x501502f940400000),
    E("CMPSS", 3, 0, 0xc010000000000000, 0x501502f940400000),
    E("CMPSS", 4, 0, 0xc0100000ffffffff, 0x501502f940400000),
    E("CMPSS", 5, 0, 0xc010000000000000, 0x501502f940400000),
    E("CMPSS", 6, 0, 0xc010000000000000, 0x501502f940400000),
    E("CMPSS", 7, 0, 0xc0100000ffffffff, 0x501502f940400000),
    E("CMPSD", 0, 0, 0x0000000000000000, 0xc002000000000000),
    E("CMPSD", 1, 0, 0xffffffffffffffff, 0xc002000000000000),
    E("CMPSD", 2, 0, 0xffffffffffffffff, 0xc002000000000000),
    E("CMPSD", 3, 0, 0x0000000000000000, 0xc002000000000000),
    E("CMPSD", 4, 0, 0xffffffffffffffff, 0xc002000000000000),
    E("CMPSD", 5, 0, 0x0000000000000000, 0xc002000000000000),
    E("CMPSD", 6, 0, 0x0000000000000000, 0xc002000000000000),
    E("CMPSD", 7, 0, 0xffffffffffffffff, 0xc002000000000000),
    E("DPPS", 255, 0, 0x50df847650df8476, 0x50df847650df8476),
    E("DPPS", 113, 0, 0x00000000c18d0000, 0x0000000000000000),
    E("DPPS", 241, 0, 0x0000000050df8476, 0x0000000000000000),
    E("DPPS", 60, 0, 0x0000000000000000, 0x409c0000409c0000),
    E("DPPD", 51, 0, 0x4013800000000000, 0x4013800000000000),
    E("DPPD", 49, 0, 0x4013800000000000, 0x0000000000000000),
    E("DPPD", 18, 0, 0x0000000000000000, 0x4018000000000000),
    E("ROUNDPS", 0, 0, 0x0000000040800000, 0x40400000c1000000),
    E("ROUNDPS", 1, 0, 0x0000000040800000, 0x40400000c1000000),
    E("ROUNDPS", 2, 0, 0x3f80000040800000, 0x40400000c0e00000),
    E("ROUNDPS", 3, 0, 0x0000000040800000, 0x40400000c0e00000),
    E("ROUNDPD", 0, 0, 0x4010000000000000, 0x0000000000000000),
    E("ROUNDPD", 1, 0, 0x4010000000000000, 0x0000000000000000),
    E("ROUNDPD", 2, 0, 0x4010000000000000, 0x3ff0000000000000),
    E("ROUNDPD", 3, 0, 0x4010000000000000, 0x0000000000000000),
    E("ROUNDSS", 0, 0, 0xc010000040800000, 0x501502f940400000),
    E("ROUNDSS", 1, 0, 0xc010000040800000, 0x501502f940400000),
    E("ROUNDSS", 2, 0, 0xc010000040800000, 0x501502f940400000),
    E("ROUNDSS", 3, 0, 0xc010000040800000, 0x501502f940400000),
    E("ROUNDSD", 0, 0, 0x4010000000000000, 0xc002000000000000),
    E("ROUNDSD", 1, 0, 0x4010000000000000, 0xc002000000000000),
    E("ROUNDSD", 2, 0, 0x4010000000000000, 0xc002000000000000),
    E("ROUNDSD", 3, 0, 0x4010000000000000, 0xc002000000000000),
    E("INSERTPS", 0, 0, 0xc010000040800000, 0x501502f940400000),
    E("INSERTPS", 16, 0, 0x408000003fc00000, 0x501502f940400000),
    E("INSERTPS", 78, 0, 0x000000003f000000, 0x0000000000000000),
    E("INSERTPS", 147, 0, 0x0000000000000000, 0x501502f940400000),
    E("INSERTPS", 197, 0, 0xc010000000000000, 0x501502f900000000),
    E("INSERTPS", 15, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSHUFD", 0, 0, 0x5aadaa045aadaa04, 0x5aadaa045aadaa04),
    E("PSHUFD", 27, 0, 0x6019106c4602b404, 0x5aadaa04705f1be5),
    E("PSHUFD", 78, 0, 0x4602b4046019106c, 0x705f1be55aadaa04),
    E("PSHUFD", 228, 0, 0x705f1be55aadaa04, 0x4602b4046019106c),
    E("PSHUFLW", 27, 0, 0xaa045aad1be5705f, 0x4602b4046019106c),
    E("PSHUFLW", 228, 0, 0x705f1be55aadaa04, 0x4602b4046019106c),
    E("PSHUFLW", 85, 0, 0x5aad5aad5aad5aad, 0x4602b4046019106c),
    E("PSHUFHW", 27, 0, 0x705f1be55aadaa04, 0x106c6019b4044602),
    E("PSHUFHW", 228, 0, 0x705f1be55aadaa04, 0x4602b4046019106c),
    E("PSHUFHW", 85, 0, 0x705f1be55aadaa04, 0x6019601960196019),
    E("PALIGNR", 0, 0, 0x705f1be55aadaa04, 0x4602b4046019106c),
    E("PALIGNR", 1, 0, 0x6c705f1be55aadaa, 0xdc4602b404601910),
    E("PALIGNR", 4, 0, 0x6019106c705f1be5, 0x1d1f65dc4602b404),
    E("PALIGNR", 8, 0, 0x4602b4046019106c, 0x131eacda1d1f65dc),
    E("PALIGNR", 15, 0, 0x1eacda1d1f65dc46, 0x1dac1daffffd7913),
    E("PALIGNR", 16, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PALIGNR", 20, 0, 0xaffffd79131eacda, 0x000000002b1dac1d),
    E("PALIGNR", 32, 0, 0x0000000000000000, 0x0000000000000000),
    E("PBLENDW", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PBLENDW", 15, 0, 0x705f1be55aadaa04, 0x2b1dac1daffffd79),
    E("PBLENDW", 165, 0, 0x131e1be51d1faa04, 0x4602ac1d6019fd79),
    E("PBLENDW", 255, 0, 0x705f1be55aadaa04, 0x4602b4046019106c),
    E("PSLLWi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSLLWi", 1, 0, 0x263c59b43a3ecbb8, 0x563a583a5ffefaf2),
    E("PSLLWi", 15, 0, 0x0000000080000000, 0x8000800080008000),
    E("PSLLWi", 16, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSLLDi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSLLDi", 3, 0, 0x98f566d0e8fb2ee0, 0x58ed60e87fffebc8),
    E("PSLLDi", 31, 0, 0x0000000000000000, 0x8000000080000000),
    E("PSLLDi", 32, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSLLQi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSLLQi", 5, 0, 0x63d59b43a3ecbb80, 0x63b583b5ffffaf20),
    E("PSLLQi", 63, 0, 0x0000000000000000, 0x8000000000000000),
    E("PSLLQi", 64, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRLWi", 1, 0, 0x098f566d0e8f32ee, 0x158e560e57ff7ebc),
    E("PSRLWi", 15, 0, 0x0000000100000000, 0x0000000100010001),
    E("PSRLWi", 16, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRLDi", 3, 0, 0x0263d59b03a3ecbb, 0x0563b58315ffffaf),
    E("PSRLDi", 31, 0, 0x0000000000000000, 0x0000000000000001),
    E("PSRLDi", 32, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLQi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRLQi", 5, 0, 0x0098f566d0e8fb2e, 0x0158ed60ed7fffeb),
    E("PSRLQi", 63, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLQi", 64, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRAWi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRAWi", 1, 0, 0x098fd66d0e8f32ee, 0x158ed60ed7fffebc),
    E("PSRAWi", 15, 0, 0x0000ffff00000000, 0x0000ffffffffffff),
    E("PSRAWi", 16, 0, 0x0000ffff00000000, 0x0000ffffffffffff),
    E("PSRADi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRADi", 3, 0, 0x0263d59b03a3ecbb, 0x0563b583f5ffffaf),
    E("PSRADi", 31, 0, 0x0000000000000000, 0x00000000ffffffff),
    E("PSRADi", 32, 0, 0x0000000000000000, 0x00000000ffffffff),
    E("PSLLDQi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSLLDQi", 1, 0, 0x1eacda1d1f65dc00, 0x1dac1daffffd7913),
    E("PSLLDQi", 7, 0, 0xdc00000000000000, 0x79131eacda1d1f65),
    E("PSLLDQi", 15, 0, 0x0000000000000000, 0xdc00000000000000),
    E("PSLLDQi", 16, 0, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDQi", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("PSRLDQi", 1, 0, 0x79131eacda1d1f65, 0x002b1dac1daffffd),
    E("PSRLDQi", 7, 0, 0x1dac1daffffd7913, 0x000000000000002b),
    E("PSRLDQi", 15, 0, 0x000000000000002b, 0x0000000000000000),
    E("PSRLDQi", 16, 0, 0x0000000000000000, 0x0000000000000000),
    E("LODSS", 0, 0, 0x00000000c0100000, 0x0000000000000000),
    E("LODSD", 0, 0, 0xc002000000000000, 0x0000000000000000),
    E("STOUPS", 0, 0, 0x131eacda1d1f65dc, 0x2b1dac1daffffd79),
    E("STOSS", 0, 0, 0x000000003fc00000, 0x0000000000000000),
    E("STOSD", 0, 0, 0x3ff8000000000000, 0x0000000000000000),
    E("ADDPS", 0, 1, 0x418c0000be800000, 0x42c1000000000000),
    E("ADDPD", 0, 1, 0xbfd0000000000000, 0x7e37e43c8800759c),
    E("ADDSS", 0, 1, 0x410c0000be800000, 0xc060000040200000),
    E("ADDSD", 0, 1, 0xbfd0000000000000, 0x7e37e43c8800759c),
    E("SUBPS", 0, 1, 0x00000000bf400000, 0xc2cf000040a00000),
    E("SUBPD", 0, 1, 0xbfe8000000000000, 0x7e37e43c8800759c),
    E("SUBSS", 0, 1, 0x410c0000bf400000, 0xc060000040200000),
    E("SUBSD", 0, 1, 0xbfe8000000000000, 0x7e37e43c8800759c),
    E("MULPS", 0, 1, 0x42992000be000000, 0xc3af0000c0c80000),
    E("MULPD", 0, 1, 0xbfc0000000000000, 0xbff0000000000000),
    E("MULSS", 0, 1, 0x410c0000be000000, 0xc060000040200000),
    E("MULSD", 0, 1, 0xbfc0000000000000, 0x7e37e43c8800759c),
    E("DIVPS", 0, 1, 0x3f800000c0000000, 0xbd0f5c29bf800000),
    E("DIVPD", 0, 1, 0xc000000000000000, 0xfff0000000000000),
    E("DIVSS", 0, 1, 0x410c0000c0000000, 0xc060000040200000),
    E("DIVSD", 0, 1, 0xc000000000000000, 0x7e37e43c8800759c),
    E("MAXPS", 0, 1, 0x410c00003e800000, 0x42c8000040200000),
    E("MAXPD", 0, 1, 0x3fd0000000000000, 0x7e37e43c8800759c),
    E("MAXSS", 0, 1, 0x410c00003e800000, 0xc060000040200000),
    E("MAXSD", 0, 1, 0x3fd0000000000000, 0x7e37e43c8800759c),
    E("MINPS", 0, 1, 0x410c0000bf000000, 0xc0600000c0200000),
    E("MINPD", 0, 1, 0xbfe0000000000000, 0x81a56e1fc2f8f359),
    E("MINSS", 0, 1, 0x410c0000bf000000, 0xc060000040200000),
    E("MINSD", 0, 1, 0xbfe0000000000000, 0x7e37e43c8800759c),
    E("ADDSUBPS", 0, 1, 0x418c0000bf400000, 0x42c1000040a00000),
    E("ADDSUBPD", 0, 1, 0xbfe8000000000000, 0x7e37e43c8800759c),
    E("HADDPS", 0, 1, 0xbf80000041040000, 0x42c3000041100000),
    E("HADDPD", 0, 1, 0x7e37e43c8800759c, 0x3fd0000000000000),
    E("HSUBPS", 0, 1, 0x40c00000c1140000, 0xc2cd0000c1080000),
    E("HSUBPD", 0, 1, 0xfe37e43c8800759c, 0x3fd0000000000000),
    E("ANDPS", 0, 1, 0x410c00003e000000, 0x4040000040200000),
    E("ANDPD", 0, 1, 0x3fc0000000000000, 0x0025641c80007118),
    E("ANDNPS", 0, 1, 0x0000000000800000, 0x0288000080000000),
    E("ANDNPD", 0, 1, 0x0010000000000000, 0x81800a0342f88241),
    E("ORPS", 0, 1, 0x410c0000bf800000, 0xc2e80000c0200000),
    E("ORPD", 0, 1, 0xbff0000000000000, 0xffb7ee3fcaf8f7dd),
    E("XORPS", 0, 1, 0x0000000081800000, 0x82a8000080000000),
    E("XORPD", 0, 1, 0x8030000000000000, 0xff928a234af886c5),
    E("UNPCKLPS", 0, 1, 0x3e800000bf000000, 0x410c0000410c0000),
    E("UNPCKLPD", 0, 1, 0xbfe0000000000000, 0x3fd0000000000000),
    E("UNPCKHPS", 0, 1, 0xc020000040200000, 0x42c80000c0600000),
    E("UNPCKHPD", 0, 1, 0x7e37e43c8800759c, 0x81a56e1fc2f8f359),
    E("MOVLHPS", 0, 1, 0x410c0000bf000000, 0x410c00003e800000),
    E("MOVHLPS", 0, 1, 0x42c80000c0200000, 0xc060000040200000),
    E("PADDB", 0, 1, 0xd3196f6145eefc7b, 0x0205ede8951a153a),
    E("PADDW", 0, 1, 0xd3196f6145eefc7b, 0x0305ede8951a163a),
    E("PADDD", 0, 1, 0xd31a6f6145eefc7b, 0x0305ede8951b163a),
    E("PADDQ", 0, 1, 0xd31a6f6245eefc7b, 0x0305ede8951b163a),
    E("PSUBB", 0, 1, 0x43f993afd7301895, 0x08132f2489f803d0),
    E("PSUBW", 0, 1, 0x42f992afd7301795, 0x07132f2488f802d0),
    E("PSUBD", 0, 1, 0x42f892afd72f1795, 0x07122f2488f802d0),
    E("PSUBQ", 0, 1, 0x42f892aed72f1795, 0x07122f2488f802d0),
    E("PADDSB", 0, 1, 0xd319806180eefc7b, 0x0205ede8951a8080),
    E("PADDSW", 0, 1, 0xd31980008000fc7b, 0x0305ede8951a8000),
    E("PADDUSB", 0, 1, 0xd319ff61ffeefc7b, 0xffffede8951affff),
    E("PADDUSW", 0, 1, 0xd319fffffffffc7b, 0xffffede8951affff),
    E("PSUBSB", 0, 1, 0x80f993afd7801895, 0x08132f8089f803d0),
    E("PSUBSW", 0, 1, 0x800092afd7301795, 0x07132f2488f802d0),
    E("PSUBUSB", 0, 1, 0x4300000000300000, 0x0000002489000300),
    E("PSUBUSW", 0, 1, 0x42f9000000000000, 0x0000000088f802d0),
    E("PAND", 0, 1, 0x08008008860f0200, 0x05080e0206018885),
    E("PANDN", 0, 1, 0x40106e513150f073, 0xf8f1d16000100130),
    E("POR", 0, 1, 0xcb19ef59bfdffa7b, 0xfdfddfe68f198db5),
    E("PXOR", 0, 1, 0xc3196f5139d0f87b, 0xf8f5d1e489180530),
    E("PCMPEQB", 0, 1, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQW", 0, 1, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQD", 0, 1, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQQ", 0, 1, 0x0000000000000000, 0x0000000000000000),
    E("PCMPGTB", 0, 1, 0x000000000000ff00, 0xffffff000000ff00),
    E("PCMPGTW", 0, 1, 0x000000000000ffff, 0xffffffff0000ffff),
    E("PCMPGTD", 0, 1, 0x0000000000000000, 0xffffffff00000000),
    E("PCMPGTQ", 0, 1, 0x0000000000000000, 0xffffffffffffffff),
    E("PMULLW", 0, 1, 0x38904bc820111198, 0xc4ac494cb5998709),
    E("PMULLD", 0, 1, 0x7cc34bc8b2b51198, 0xfd9a494cb0c88709),
    E("PMULHW", 0, 1, 0xdf1308c1202fff78, 0xfff5fe26fd52355c),
    E("PMULHUW", 0, 1, 0x27237822661d0980, 0x05010cac03634b96),
    E("PMULHRSW", 0, 1, 0xbe261183405efef0, 0xffecfc4dfaa56ab9),
    E("PMULUDQ", 0, 1, 0x661dae43b2b51198, 0x036405deb0c88709),
    E("PMULDQ", 0, 1, 0x202eb1c8b2b51198, 0xfd527c29b0c88709),
    E("PMADDWD", 0, 1, 0xe7d484581fa731a9, 0xfe1c0df832af3ca2),
    E("PMADDUBSW", 0, 1, 0x27a8f9b60c93030c, 0xff9d317e03f397f5),
    E("PSADBW", 0, 1, 0x00000000000002b4, 0x000000000000039e),
    E("PAVGB", 0, 1, 0x6a0db831a3777e3e, 0x818377744b0d8b9d),
    E("PAVGW", 0, 1, 0x698db7b1a2f77e3e, 0x818376f44a8d8b1d),
    E("PMAXSB", 0, 1, 0x4810ee59b75f0a73, 0x050c0e6206118cb5),
    E("PMAXSW", 0, 1, 0x4810ee59b75f0a08, 0x050c0e8606118c85),
    E("PMAXSD", 0, 1, 0x4810ee59b75ff273, 0x050c0e86061189b5),
    E("PMAXUB", 0, 1, 0x8b10ee59b78ff273, 0xfdf9df868f118cb5),
    E("PMAXUW", 0, 1, 0x8b09ee59b75ff273, 0xfdf9df628f098c85),
    E("PMAXUD", 0, 1, 0x8b098108b75ff273, 0xfdf9df628f098c85),
    E("PMINSB", 0, 1, 0x8b0981088e8ff208, 0xfdf9df868f098985),
    E("PMINSW", 0, 1, 0x8b0981088e8ff273, 0xfdf9df628f0989b5),
    E("PMINSD", 0, 1, 0x8b0981088e8f0a08, 0xfdf9df628f098c85),
    E("PMINUB", 0, 1, 0x480981088e5f0a08, 0x050c0e6206098985),
    E("PMINUW", 0, 1, 0x481081088e8f0a08, 0x050c0e86061189b5),
    E("PMINUD", 0, 1, 0x4810ee598e8f0a08, 0x050c0e86061189b5),
    E("PSIGNB", 0, 1, 0x8b097f08728ff608, 0xfbf4f2868f09747b),
    E("PSIGNW", 0, 1, 0x8b097ef87171f5f8, 0xfaf4f17a8f09737b),
    E("PSIGND", 0, 1, 0x8b0981087170f5f8, 0xfaf3f17a8f098c85),
    E("PSHUFB", 0, 1, 0x8508008c0005008e, 0x0000008f090a0000),
    E("PHADDW", 0, 1, 0x13921b8e0c119897, 0xdd5b8fc63669a9d2),
    E("PHADDD", 0, 1, 0x94159b0b19988b10, 0x040b6917ff70e0cc),
    E("PHADDSW", 0, 1, 0x1392800080009897, 0xdd5b8fc63669a9d2),
    E("PHSUBW", 0, 1, 0x097afd7cf5ff7b79, 0xe16983a4a6493b14),
    E("PHSUBD", 0, 1, 0x89fd7dff03858900, 0x0817aa536f4f041a),
    E("PHSUBSW", 0, 1, 0x097afd7cf5ff7b79, 0xe16983a4a6493b14),
    E("PUNPCKLBW", 0, 1, 0xb78e5f8ff20a7308, 0x488b1009ee815908),
    E("PUNPCKLWD", 0, 1, 0xb75f8e8ff2730a08, 0x48108b09ee598108),
    E("PUNPCKLDQ", 0, 1, 0xb75ff2738e8f0a08, 0x4810ee598b098108),
    E("PUNPCKLQDQ", 0, 1, 0x8b0981088e8f0a08, 0x4810ee59b75ff273),
    E("PUNPCKHBW", 0, 1, 0x068f1109898cb585, 0xfd05f90cdf0e6286),
    E("PUNPCKHWD", 0, 1, 0x06118f0989b58c85, 0xfdf9050cdf620e86),
    E("PUNPCKHDQ", 0, 1, 0x061189b58f098c85, 0xfdf9df62050c0e86),
    E("PUNPCKHQDQ", 0, 1, 0x050c0e868f098c85, 0xfdf9df62061189b5),
    E("PACKSSWB", 0, 1, 0x7f7f80808080807f, 0x80807f807f808080),
    E("PACKSSDW", 0, 1, 0x7fff800080008000, 0x80007fff7fff8000),
    E("PACKUSWB", 0, 1, 0xffff0000000000ff, 0x0000ff00ff000000),
    E("PACKUSDW", 0, 1, 0xffff000000000000, 0x0000ffffffff0000),
    E("PSLLWv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSLLWv", 3, 1, 0x5848084074785040, 0x2860743078486428),
    E("PSLLWv", 17, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSLLWv", 70, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSLLDv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSLLDv", 3, 1, 0x584c084074785040, 0x28607430784c6428),
    E("PSLLDv", 17, 1, 0x0210000014100000, 0x1d0c0000190a0000),
    E("PSLLDv", 70, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSLLQv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSLLQv", 3, 1, 0x584c084474785040, 0x28607434784c6428),
    E("PSLLQv", 17, 1, 0x02111d1e14100000, 0x1d0d1e13190a0000),
    E("PSLLQv", 70, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRLWv", 3, 1, 0x1161102111d10141, 0x00a101d011e11190),
    E("PSRLWv", 17, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWv", 70, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRLDv", 3, 1, 0x1161302111d1e141, 0x00a181d011e13190),
    E("PSRLDv", 17, 1, 0x0000458400004747, 0x0000028600004784),
    E("PSRLDv", 70, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLQv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRLQv", 3, 1, 0x1161302111d1e141, 0x00a181d0d1e13190),
    E("PSRLQv", 17, 1, 0x00004584c0844747, 0x0000028607434784),
    E("PSRLQv", 70, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRAWv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRAWv", 3, 1, 0xf161f021f1d10141, 0x00a101d0f1e1f190),
    E("PSRAWv", 17, 1, 0xffffffffffff0000, 0x00000000ffffffff),
    E("PSRAWv", 70, 1, 0xffffffffffff0000, 0x00000000ffffffff),
    E("PSRADv", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRADv", 3, 1, 0xf1613021f1d1e141, 0x00a181d0f1e13190),
    E("PSRADv", 17, 1, 0xffffc584ffffc747, 0x00000286ffffc784),
    E("PSRADv", 70, 1, 0xffffffffffffffff, 0x00000000ffffffff),
    E("SQRTPS", 0, 1, 0x403d5087ffc00000, 0xffc000003fca62c2, true),
    E("SQRTPD", 0, 1, 0xfff8000000000000, 0x5f138d352e5096af, true),
    E("SQRTSS", -1, 1, 0x00000000ffc00000, 0x0000000000000000, true),
    E("SQRTSD", -2, 1, 0xfff8000000000000, 0x0000000000000000, true),
    E("CVTPS2DQ", 0, 1, 0x0000000900000000, 0xfffffffc00000002),
    E("CVTTPS2DQ", 0, 1, 0x0000000800000000, 0xfffffffd00000002),
    E("CVTPD2DQ", 0, 1, 0x8000000000000000, 0x0000000000000000, true),
    E("CVTTPD2DQ", 0, 1, 0x8000000000000000, 0x0000000000000000, true),
    E("CVTPS2PD", 0, 1, 0x0000000000000000, 0xbffc000000000000),
    E("CVTPD2PS", 0, 1, 0x7f800000bf000000, 0x0000000000000000),
    E("CVTSS2SD", -2, 1, 0x0000000000000000, 0x0000000000000000),
    E("CVTSD2SS", -1, 1, 0x00000000bf000000, 0x0000000000000000),
    E("MOVDDUP", 0, 1, 0xbfe0000000000000, 0xbfe0000000000000),
    E("MOVSLDUP", 0, 1, 0xbf000000bf000000, 0x4020000040200000),
    E("MOVSHDUP", 0, 1, 0x410c0000410c0000, 0xc0600000c0600000),
    E("LODUPS", 0, 1, 0x410c0000bf000000, 0xc060000040200000),
    E("LODAPS", 0, 1, 0x410c0000bf000000, 0xc060000040200000),
    E("LODUPD", 0, 1, 0xbfe0000000000000, 0x7e37e43c8800759c),
    E("LODAPD", 0, 1, 0xbfe0000000000000, 0x7e37e43c8800759c),
    E("PABSB", 0, 1, 0x75097f0872710a08, 0x050c0e7a7109747b),
    E("PABSW", 0, 1, 0x74f77ef871710a08, 0x050c0e8670f7737b),
    E("PABSD", 0, 1, 0x74f67ef87170f5f8, 0x050c0e8670f6737b),
    E("CVTDQ2PS", 0, 1, 0xcee9ecfecee2e1ec, 0x4ca181d1cee1ece7),
    E("CVTDQ2PD", 0, 1, 0xc1dc5c3d7e000000, 0xc1dd3d9fbe000000),
    E("PMOVSXBW", 0, 1, 0xff8eff8f000a0008, 0xff8b0009ff810008),
    E("PMOVSXBD", 0, 1, 0x0000000a00000008, 0xffffff8effffff8f),
    E("PMOVSXBQ", 0, 1, 0x0000000000000008, 0x000000000000000a),
    E("PMOVSXWD", 0, 1, 0xffff8e8f00000a08, 0xffff8b09ffff8108),
    E("PMOVSXWQ", 0, 1, 0x0000000000000a08, 0xffffffffffff8e8f),
    E("PMOVSXDQ", 0, 1, 0xffffffff8e8f0a08, 0xffffffff8b098108),
    E("PMOVZXBW", 0, 1, 0x008e008f000a0008, 0x008b000900810008),
    E("PMOVZXBD", 0, 1, 0x0000000a00000008, 0x0000008e0000008f),
    E("PMOVZXBQ", 0, 1, 0x0000000000000008, 0x000000000000000a),
    E("PMOVZXWD", 0, 1, 0x00008e8f00000a08, 0x00008b0900008108),
    E("PMOVZXWQ", 0, 1, 0x0000000000000a08, 0x0000000000008e8f),
    E("PMOVZXDQ", 0, 1, 0x000000008e8f0a08, 0x000000008b098108),
    E("LODDQU", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("LODDQA", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("SHUFPS", 0, 1, 0xbf000000bf000000, 0x3e8000003e800000),
    E("SHUFPS", 27, 1, 0x40200000c0600000, 0x3e800000410c0000),
    E("SHUFPS", 78, 1, 0xc060000040200000, 0x410c00003e800000),
    E("SHUFPS", 228, 1, 0x410c0000bf000000, 0x42c80000c0200000),
    E("SHUFPS", 165, 1, 0x410c0000410c0000, 0xc0200000c0200000),
    E("SHUFPD", 0, 1, 0xbfe0000000000000, 0x3fd0000000000000),
    E("SHUFPD", 1, 1, 0x7e37e43c8800759c, 0x3fd0000000000000),
    E("SHUFPD", 2, 1, 0xbfe0000000000000, 0x81a56e1fc2f8f359),
    E("SHUFPD", 3, 1, 0x7e37e43c8800759c, 0x81a56e1fc2f8f359),
    E("BLENDPS", 0, 1, 0x410c0000bf000000, 0xc060000040200000),
    E("BLENDPS", 5, 1, 0x410c00003e800000, 0xc0600000c0200000),
    E("BLENDPS", 10, 1, 0x410c0000bf000000, 0x42c8000040200000),
    E("BLENDPS", 15, 1, 0x410c00003e800000, 0x42c80000c0200000),
    E("BLENDPD", 0, 1, 0xbfe0000000000000, 0x7e37e43c8800759c),
    E("BLENDPD", 1, 1, 0x3fd0000000000000, 0x7e37e43c8800759c),
    E("BLENDPD", 2, 1, 0xbfe0000000000000, 0x81a56e1fc2f8f359),
    E("BLENDPD", 3, 1, 0x3fd0000000000000, 0x81a56e1fc2f8f359),
    E("CMPPS", 0, 1, 0xffffffff00000000, 0x0000000000000000),
    E("CMPPS", 1, 1, 0x00000000ffffffff, 0xffffffff00000000),
    E("CMPPS", 2, 1, 0xffffffffffffffff, 0xffffffff00000000),
    E("CMPPS", 3, 1, 0x0000000000000000, 0x0000000000000000),
    E("CMPPS", 4, 1, 0x00000000ffffffff, 0xffffffffffffffff),
    E("CMPPS", 5, 1, 0xffffffff00000000, 0x00000000ffffffff),
    E("CMPPS", 6, 1, 0x0000000000000000, 0x00000000ffffffff),
    E("CMPPS", 7, 1, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 0, 1, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 1, 1, 0xffffffffffffffff, 0x0000000000000000),
    E("CMPPD", 2, 1, 0xffffffffffffffff, 0x0000000000000000),
    E("CMPPD", 3, 1, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 4, 1, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 5, 1, 0x0000000000000000, 0xffffffffffffffff),
    E("CMPPD", 6, 1, 0x0000000000000000, 0xffffffffffffffff),
    E("CMPPD", 7, 1, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPSS", 0, 1, 0x410c000000000000, 0xc060000040200000),
    E("CMPSS", 1, 1, 0x410c0000ffffffff, 0xc060000040200000),
    E("CMPSS", 2, 1, 0x410c0000ffffffff, 0xc060000040200000),
    E("CMPSS", 3, 1, 0x410c000000000000, 0xc060000040200000),
    E("CMPSS", 4, 1, 0x410c0000ffffffff, 0xc060000040200000),
    E("CMPSS", 5, 1, 0x410c000000000000, 0xc060000040200000),
    E("CMPSS", 6, 1, 0x410c000000000000, 0xc060000040200000),
    E("CMPSS", 7, 1, 0x410c0000ffffffff, 0xc060000040200000),
    E("CMPSD", 0, 1, 0x0000000000000000, 0x7e37e43c8800759c),
    E("CMPSD", 1, 1, 0xffffffffffffffff, 0x7e37e43c8800759c),
    E("CMPSD", 2, 1, 0xffffffffffffffff, 0x7e37e43c8800759c),
    E("CMPSD", 3, 1, 0x0000000000000000, 0x7e37e43c8800759c),
    E("CMPSD", 4, 1, 0xffffffffffffffff, 0x7e37e43c8800759c),
    E("CMPSD", 5, 1, 0x0000000000000000, 0x7e37e43c8800759c),
    E("CMPSD", 6, 1, 0x0000000000000000, 0x7e37e43c8800759c),
    E("CMPSD", 7, 1, 0xffffffffffffffff, 0x7e37e43c8800759c),
    E("DPPS", 255, 1, 0xc38be800c38be800, 0xc38be800c38be800),
    E("DPPS", 113, 1, 0x00000000428c6000, 0x0000000000000000),
    E("DPPS", 241, 1, 0x00000000c38be800, 0x0000000000000000),
    E("DPPS", 60, 1, 0x0000000000000000, 0x4298e0004298e000),
    E("DPPD", 51, 1, 0xbff2000000000000, 0xbff2000000000000),
    E("DPPD", 49, 1, 0xbff2000000000000, 0x0000000000000000),
    E("DPPD", 18, 1, 0x0000000000000000, 0xbfc0000000000000),
    E("ROUNDPS", 0, 1, 0x4110000000000000, 0x42c80000c0000000),
    E("ROUNDPS", 1, 1, 0x4100000000000000, 0x42c80000c0400000),
    E("ROUNDPS", 2, 1, 0x411000003f800000, 0x42c80000c0000000),
    E("ROUNDPS", 3, 1, 0x4100000000000000, 0x42c80000c0000000),
    E("ROUNDPD", 0, 1, 0x0000000000000000, 0x8000000000000000),
    E("ROUNDPD", 1, 1, 0x0000000000000000, 0xbff0000000000000),
    E("ROUNDPD", 2, 1, 0x3ff0000000000000, 0x8000000000000000),
    E("ROUNDPD", 3, 1, 0x0000000000000000, 0x8000000000000000),
    E("ROUNDSS", 0, 1, 0x410c000000000000, 0xc060000040200000),
    E("ROUNDSS", 1, 1, 0x410c000000000000, 0xc060000040200000),
    E("ROUNDSS", 2, 1, 0x410c00003f800000, 0xc060000040200000),
    E("ROUNDSS", 3, 1, 0x410c000000000000, 0xc060000040200000),
    E("ROUNDSD", 0, 1, 0x0000000000000000, 0x7e37e43c8800759c),
    E("ROUNDSD", 1, 1, 0x0000000000000000, 0x7e37e43c8800759c),
    E("ROUNDSD", 2, 1, 0x3ff0000000000000, 0x7e37e43c8800759c),
    E("ROUNDSD", 3, 1, 0x0000000000000000, 0x7e37e43c8800759c),
    E("INSERTPS", 0, 1, 0x410c00003e800000, 0xc060000040200000),
    E("INSERTPS", 16, 1, 0x3e800000bf000000, 0xc060000040200000),
    E("INSERTPS", 78, 1, 0x00000000410c0000, 0x0000000000000000),
    E("INSERTPS", 147, 1, 0x0000000000000000, 0xc060000040200000),
    E("INSERTPS", 197, 1, 0x410c000000000000, 0xc060000000000000),
    E("INSERTPS", 15, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSHUFD", 0, 1, 0xb75ff273b75ff273, 0xb75ff273b75ff273),
    E("PSHUFD", 27, 1, 0x061189b5fdf9df62, 0xb75ff2734810ee59),
    E("PSHUFD", 78, 1, 0xfdf9df62061189b5, 0x4810ee59b75ff273),
    E("PSHUFD", 228, 1, 0x4810ee59b75ff273, 0xfdf9df62061189b5),
    E("PSHUFLW", 27, 1, 0xf273b75fee594810, 0xfdf9df62061189b5),
    E("PSHUFLW", 228, 1, 0x4810ee59b75ff273, 0xfdf9df62061189b5),
    E("PSHUFLW", 85, 1, 0xb75fb75fb75fb75f, 0xfdf9df62061189b5),
    E("PSHUFHW", 27, 1, 0x4810ee59b75ff273, 0x89b50611df62fdf9),
    E("PSHUFHW", 228, 1, 0x4810ee59b75ff273, 0xfdf9df62061189b5),
    E("PSHUFHW", 85, 1, 0x4810ee59b75ff273, 0x0611061106110611),
    E("PALIGNR", 0, 1, 0x4810ee59b75ff273, 0xfdf9df62061189b5),
    E("PALIGNR", 1, 1, 0xb54810ee59b75ff2, 0x08fdf9df62061189),
    E("PALIGNR", 4, 1, 0x061189b54810ee59, 0x8e8f0a08fdf9df62),
    E("PALIGNR", 8, 1, 0xfdf9df62061189b5, 0x8b0981088e8f0a08),
    E("PALIGNR", 15, 1, 0x0981088e8f0a08fd, 0x0c0e868f098c858b),
    E("PALIGNR", 16, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PALIGNR", 20, 1, 0x8f098c858b098108, 0x00000000050c0e86),
    E("PALIGNR", 32, 1, 0x0000000000000000, 0x0000000000000000),
    E("PBLENDW", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PBLENDW", 15, 1, 0x4810ee59b75ff273, 0x050c0e868f098c85),
    E("PBLENDW", 165, 1, 0x8b09ee598e8ff273, 0xfdf90e8606118c85),
    E("PBLENDW", 255, 1, 0x4810ee59b75ff273, 0xfdf9df62061189b5),
    E("PSLLWi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSLLWi", 1, 1, 0x161202101d1e1410, 0x0a181d0c1e12190a),
    E("PSLLWi", 15, 1, 0x8000000080000000, 0x0000000080008000),
    E("PSLLWi", 16, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSLLDi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSLLDi", 3, 1, 0x584c084074785040, 0x28607430784c6428),
    E("PSLLDi", 31, 1, 0x0000000000000000, 0x0000000080000000),
    E("PSLLDi", 32, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSLLQi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSLLQi", 5, 1, 0x61302111d1e14100, 0xa181d0d1e13190a0),
    E("PSLLQi", 63, 1, 0x0000000000000000, 0x8000000000000000),
    E("PSLLQi", 64, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRLWi", 1, 1, 0x4584408447470504, 0x0286074347844642),
    E("PSRLWi", 15, 1, 0x0001000100010000, 0x0000000000010001),
    E("PSRLWi", 16, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRLDi", 3, 1, 0x1161302111d1e141, 0x00a181d011e13190),
    E("PSRLDi", 31, 1, 0x0000000100000001, 0x0000000000000001),
    E("PSRLDi", 32, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLQi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRLQi", 5, 1, 0x04584c0844747850, 0x0028607434784c64),
    E("PSRLQi", 63, 1, 0x0000000000000001, 0x0000000000000000),
    E("PSRLQi", 64, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRAWi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRAWi", 1, 1, 0xc584c084c7470504, 0x02860743c784c642),
    E("PSRAWi", 15, 1, 0xffffffffffff0000, 0x00000000ffffffff),
    E("PSRAWi", 16, 1, 0xffffffffffff0000, 0x00000000ffffffff),
    E("PSRADi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRADi", 3, 1, 0xf1613021f1d1e141, 0x00a181d0f1e13190),
    E("PSRADi", 31, 1, 0xffffffffffffffff, 0x00000000ffffffff),
    E("PSRADi", 32, 1, 0xffffffffffffffff, 0x00000000ffffffff),
    E("PSLLDQi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSLLDQi", 1, 1, 0x0981088e8f0a0800, 0x0c0e868f098c858b),
    E("PSLLDQi", 7, 1, 0x0800000000000000, 0x858b0981088e8f0a),
    E("PSLLDQi", 15, 1, 0x0000000000000000, 0x0800000000000000),
    E("PSLLDQi", 16, 1, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDQi", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("PSRLDQi", 1, 1, 0x858b0981088e8f0a, 0x00050c0e868f098c),
    E("PSRLDQi", 7, 1, 0x0c0e868f098c858b, 0x0000000000000005),
    E("PSRLDQi", 15, 1, 0x0000000000000005, 0x0000000000000000),
    E("PSRLDQi", 16, 1, 0x0000000000000000, 0x0000000000000000),
    E("LODSS", 0, 1, 0x00000000410c0000, 0x0000000000000000),
    E("LODSD", 0, 1, 0x7e37e43c8800759c, 0x0000000000000000),
    E("STOUPS", 0, 1, 0x8b0981088e8f0a08, 0x050c0e868f098c85),
    E("STOSS", 0, 1, 0x00000000bf000000, 0x0000000000000000),
    E("STOSD", 0, 1, 0xbfe0000000000000, 0x0000000000000000),
    E("ADDPS", 0, 2, 0x0000000000000000, 0x0000000040600000),
    E("ADDPD", 0, 2, 0xbff0000000000000, 0x3ff0000000000000),
    E("ADDSS", 0, 2, 0xbfc0000000000000, 0x8000000000000000),
    E("ADDSD", 0, 2, 0xbff0000000000000, 0xbff8000000000000),
    E("SUBPS", 0, 2, 0xc040000040a00000, 0x80000000c0600000),
    E("SUBPD", 0, 2, 0x4018000000000000, 0xc010000000000000),
    E("SUBSS", 0, 2, 0xbfc0000040a00000, 0x8000000000000000),
    E("SUBSD", 0, 2, 0x4018000000000000, 0xbff8000000000000),
    E("MULPS", 0, 2, 0xc0100000c0c80000, 0x8000000000000000),
    E("MULPD", 0, 2, 0xc021800000000000, 0xc00e000000000000),
    E("MULSS", 0, 2, 0xbfc00000c0c80000, 0x8000000000000000),
    E("MULSD", 0, 2, 0xc021800000000000, 0xbff8000000000000),
    E("DIVPS", 0, 2, 0xbf800000bf800000, 0xffc0000000000000, true),
    E("DIVPD", 0, 2, 0xbfe6db6db6db6db7, 0xbfe3333333333333),
    E("DIVSS", 0, 2, 0xbfc00000bf800000, 0x8000000000000000),
    E("DIVSD", 0, 2, 0xbfe6db6db6db6db7, 0xbff8000000000000),
    E("MAXPS", 0, 2, 0x3fc0000040200000, 0x0000000040600000),
    E("MAXPD", 0, 2, 0x4004000000000000, 0x4004000000000000),
    E("MAXSS", 0, 2, 0xbfc0000040200000, 0x8000000000000000),
    E("MAXSD", 0, 2, 0x4004000000000000, 0xbff8000000000000),
    E("MINPS", 0, 2, 0xbfc00000c0200000, 0x0000000000000000),
    E("MINPD", 0, 2, 0xc00c000000000000, 0xbff8000000000000),
    E("MINSS", 0, 2, 0xbfc00000c0200000, 0x8000000000000000),
    E("MINSD", 0, 2, 0xc00c000000000000, 0xbff8000000000000),
    E("ADDSUBPS", 0, 2, 0x0000000040a00000, 0x00000000c0600000),
    E("ADDSUBPD", 0, 2, 0x4018000000000000, 0x3ff0000000000000),
    E("HADDPS", 0, 2, 0x000000003f800000, 0x40600000bf800000),
    E("HADDPD", 0, 2, 0x3ff0000000000000, 0xbff0000000000000),
    E("HSUBPS", 0, 2, 0x0000000040800000, 0x40600000c0800000),
    E("HSUBPD", 0, 2, 0x4010000000000000, 0xc018000000000000),
    E("ANDPS", 0, 2, 0x3fc0000040200000, 0x0000000000000000),
    E("ANDPD", 0, 2, 0x4004000000000000, 0x0000000000000000),
    E("ANDNPS", 0, 2, 0x0000000080000000, 0x0000000040600000),
    E("ANDNPD", 0, 2, 0x8008000000000000, 0x4004000000000000),
    E("ORPS", 0, 2, 0xbfc00000c0200000, 0x8000000040600000),
    E("ORPD", 0, 2, 0xc00c000000000000, 0xfffc000000000000),
    E("XORPS", 0, 2, 0x8000000080000000, 0x8000000040600000),
    E("XORPD", 0, 2, 0x8008000000000000, 0xfffc000000000000),
    E("UNPCKLPS", 0, 2, 0xc020000040200000, 0x3fc00000bfc00000),
    E("UNPCKLPD", 0, 2, 0x4004000000000000, 0xc00c000000000000),
    E("UNPCKHPS", 0, 2, 0x4060000000000000, 0x0000000080000000),
    E("UNPCKHPD", 0, 2, 0xbff8000000000000, 0x4004000000000000),
    E("MOVLHPS", 0, 2, 0xbfc0000040200000, 0x3fc00000c0200000),
    E("MOVHLPS", 0, 2, 0x0000000040600000, 0x8000000000000000),
    E("PADDB", 0, 2, 0x2c6adfde33fc7fff, 0xdd5284cc662feead),
    E("PADDW", 0, 2, 0x2d6adfde33fc7fff, 0xde5284cc672feead),
    E("PADDD", 0, 2, 0x2d6adfde33fd7fff, 0xde5284cc672feead),
    E("PADDQ", 0, 2, 0x2d6adfdf33fd7fff, 0xde5284cd672feead),
    E("PSUBB", 0, 2, 0xd4962122cd048101, 0x23ae7c349ad11253),
    E("PSUBW", 0, 2, 0xd3962122cd048101, 0x22ae7c3499d11253),
    E("PSUBD", 0, 2, 0xd3962122cd038101, 0x22ae7c3499d11253),
    E("PSUBQ", 0, 2, 0xd3962121cd038101, 0x22ae7c3399d11253),
    E("PADDSB", 0, 2, 0x8080dfde80fc80ff, 0xdd8084cc8080eead),
    E("PADDSW", 0, 2, 0x8000dfde80008000, 0xde5284cc8000eead),
    E("PADDUSB", 0, 2, 0xffffdfdefffcffff, 0xddff84ccffffeead),
    E("PADDUSW", 0, 2, 0xffffdfdeffffffff, 0xde5284ccffffeead),
    E("PSUBSB", 0, 2, 0xd4968080cd808180, 0x80ae80809ad18080),
    E("PSUBSW", 0, 2, 0xd3968000cd048101, 0x8000800099d18000),
    E("PSUBUSB", 0, 2, 0x0000212200040001, 0x23007c3400001253),
    E("PSUBUSW", 0, 2, 0x0000212200000000, 0x22ae7c3400001253),
    E("PAND", 0, 2, 0x8080000080008000, 0x0080000080800000),
    E("PANDN", 0, 2, 0x2c6a5f5e337c7f7f, 0x5d52044c662f6e2d),
    E("POR", 0, 2, 0xaceadfdeb3fcffff, 0xddd284cce6afeead),
    E("PXOR", 0, 2, 0x2c6adfde33fc7fff, 0xdd5284cc662feead),
    E("PCMPEQB", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQW", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQD", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PCMPEQQ", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PCMPGTB", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PCMPGTW", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PCMPGTD", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PCMPGTQ", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("PMULLW", 0, 2, 0x7500af00be003f80, 0xe9002600d7809680),
    E("PMULLD", 0, 2, 0x53deaf007dbf3f80, 0x11282600a54d9680),
    E("PMULHW", 0, 2, 0x2961d080261b0040, 0xd145fddc0c9bc920),
    E("PMULHUW", 0, 2, 0x56cb2fde5a17803f, 0x2f17022873ca374d),
    E("PMULHRSW", 0, 2, 0x52c3a1014c370080, 0xa28cfbb819389241),
    E("PMULUDQ", 0, 2, 0x5a1898577dbf3f80, 0x73cb8298a54d9680),
    E("PMULDQ", 0, 2, 0x261b18587dbf3f80, 0x0c9b93eba54d9680),
    E("PMADDWD", 0, 2, 0xf9e22400265bfd80, 0xcf220f00d5bc6e00),
    E("PMADDUBSW", 0, 2, 0xcb005e8017803f00, 0x17802800ca804d80),
    E("PSADBW", 0, 2, 0x0000000000000190, 0x000000000000021f),
    E("PAVGB", 0, 2, 0x96b5706f9a7ec080, 0x6fa94266b3987757),
    E("PAVGW", 0, 2, 0x96b56fef99fec000, 0x6f294266b3987757),
    E("PMAXSB", 0, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PMAXSW", 0, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PMAXSD", 0, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PMAXUB", 0, 2, 0xacea8080b380ff80, 0x80d28080e6af8080),
    E("PMAXUW", 0, 2, 0xacea8080b37cff7f, 0x80808080e6af8080),
    E("PMAXUD", 0, 2, 0xacea5f5eb37cff7f, 0x80808080e6af6e2d),
    E("PMINSB", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PMINSW", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PMINSD", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PMINUB", 0, 2, 0x80805f5e807c807f, 0x5d80044c80806e2d),
    E("PMINUW", 0, 2, 0x80805f5e80808080, 0x5dd2044c80806e2d),
    E("PMINUD", 0, 2, 0x8080808080808080, 0x5dd2044c80808080),
    E("PSIGNB", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSIGNW", 0, 2, 0x7f8080807f807f80, 0x808080807f808080),
    E("PSIGND", 0, 2, 0x7f7f7f807f7f7f80, 0x808080807f7f7f80),
    E("PSHUFB", 0, 2, 0x0000808000800080, 0x8000808000008080),
    E("PHADDW", 0, 2, 0x0100010001000100, 0x621e54dc0c48b2fb),
    E("PHADDD", 0, 2, 0x0101010001010100, 0x4481727960675edd),
    E("PHADDSW", 0, 2, 0x8000800080008000, 0x621e54dc0c48b2fb),
    E("PHSUBW", 0, 2, 0x0000000000000000, 0xa67a877eb2744c03),
    E("PHSUBD", 0, 2, 0x0000000000000000, 0x88dd69e10692a021),
    E("PHSUBSW", 0, 2, 0x0000000000000000, 0xa67a7fff7fff4c03),
    E("PUNPCKLBW", 0, 2, 0xb3807c80ff807f80, 0xac80ea805f805e80),
    E("PUNPCKLWD", 0, 2, 0xb37c8080ff7f8080, 0xacea80805f5e8080),
    E("PUNPCKLDQ", 0, 2, 0xb37cff7f80808080, 0xacea5f5e80808080),
    E("PUNPCKLQDQ", 0, 2, 0x8080808080808080, 0xacea5f5eb37cff7f),
    E("PUNPCKHBW", 0, 2, 0xe680af806e802d80, 0x5d80d28004804c80),
    E("PUNPCKHWD", 0, 2, 0xe6af80806e2d8080, 0x5dd28080044c8080),
    E("PUNPCKHDQ", 0, 2, 0xe6af6e2d80808080, 0x5dd2044c80808080),
    E("PUNPCKHQDQ", 0, 2, 0x8080808080808080, 0x5dd2044ce6af6e2d),
    E("PACKSSWB", 0, 2, 0x8080808080808080, 0x7f7f807f807f8080),
    E("PACKSSDW", 0, 2, 0x8000800080008000, 0x7fff800080008000),
    E("PACKUSWB", 0, 2, 0x0000000000000000, 0xffff00ff00ff0000),
    E("PACKUSDW", 0, 2, 0x0000000000000000, 0xffff000000000000),
    E("PSLLWv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSLLWv", 3, 2, 0x0400040004000400, 0x0400040004000400),
    E("PSLLWv", 17, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLWv", 70, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLDv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSLLDv", 3, 2, 0x0404040004040400, 0x0404040004040400),
    E("PSLLDv", 17, 2, 0x0100000001000000, 0x0100000001000000),
    E("PSLLDv", 70, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLQv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSLLQv", 3, 2, 0x0404040404040400, 0x0404040404040400),
    E("PSLLQv", 17, 2, 0x0101010101000000, 0x0101010101000000),
    E("PSLLQv", 70, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRLWv", 3, 2, 0x1010101010101010, 0x1010101010101010),
    E("PSRLWv", 17, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWv", 70, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRLDv", 3, 2, 0x1010101010101010, 0x1010101010101010),
    E("PSRLDv", 17, 2, 0x0000404000004040, 0x0000404000004040),
    E("PSRLDv", 70, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLQv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRLQv", 3, 2, 0x1010101010101010, 0x1010101010101010),
    E("PSRLQv", 17, 2, 0x0000404040404040, 0x0000404040404040),
    E("PSRLQv", 70, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRAWv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRAWv", 3, 2, 0xf010f010f010f010, 0xf010f010f010f010),
    E("PSRAWv", 17, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("PSRAWv", 70, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("PSRADv", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRADv", 3, 2, 0xf0101010f0101010, 0xf0101010f0101010),
    E("PSRADv", 17, 2, 0xffffc040ffffc040, 0xffffc040ffffc040),
    E("PSRADv", 70, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("SQRTPS", 0, 2, 0xffc000003fca62c2, 0x8000000000000000, true),
    E("SQRTPD", 0, 2, 0x3ff94c583ada5b53, 0xfff8000000000000, true),
    E("SQRTSS", -1, 2, 0x000000003fca62c2, 0x0000000000000000),
    E("SQRTSD", -2, 2, 0x3ff94c583ada5b53, 0x0000000000000000),
    E("CVTPS2DQ", 0, 2, 0xfffffffe00000002, 0x0000000000000000),
    E("CVTTPS2DQ", 0, 2, 0xffffffff00000002, 0x0000000000000000),
    E("CVTPD2DQ", 0, 2, 0xfffffffe00000002, 0x0000000000000000),
    E("CVTTPD2DQ", 0, 2, 0xffffffff00000002, 0x0000000000000000),
    E("CVTPS2PD", 0, 2, 0x0000000000000000, 0x4000800000000000),
    E("CVTPD2PS", 0, 2, 0xbfc0000040200000, 0x0000000000000000),
    E("CVTSS2SD", -2, 2, 0x0000000000000000, 0x0000000000000000),
    E("CVTSD2SS", -1, 2, 0x0000000040200000, 0x0000000000000000),
    E("MOVDDUP", 0, 2, 0x4004000000000000, 0x4004000000000000),
    E("MOVSLDUP", 0, 2, 0x4020000040200000, 0x0000000000000000),
    E("MOVSHDUP", 0, 2, 0xbfc00000bfc00000, 0x8000000080000000),
    E("LODUPS", 0, 2, 0xbfc0000040200000, 0x8000000000000000),
    E("LODAPS", 0, 2, 0xbfc0000040200000, 0x8000000000000000),
    E("LODUPD", 0, 2, 0x4004000000000000, 0xbff8000000000000),
    E("LODAPD", 0, 2, 0x4004000000000000, 0xbff8000000000000),
    E("PABSB", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PABSW", 0, 2, 0x7f807f807f807f80, 0x7f807f807f807f80),
    E("PABSD", 0, 2, 0x7f7f7f807f7f7f80, 0x7f7f7f807f7f7f80),
    E("CVTDQ2PS", 0, 2, 0xcefefeffcefefeff, 0xcefefeffcefefeff),
    E("CVTDQ2PD", 0, 2, 0xc1dfdfdfe0000000, 0xc1dfdfdfe0000000),
    E("PMOVSXBW", 0, 2, 0xff80ff80ff80ff80, 0xff80ff80ff80ff80),
    E("PMOVSXBD", 0, 2, 0xffffff80ffffff80, 0xffffff80ffffff80),
    E("PMOVSXBQ", 0, 2, 0xffffffffffffff80, 0xffffffffffffff80),
    E("PMOVSXWD", 0, 2, 0xffff8080ffff8080, 0xffff8080ffff8080),
    E("PMOVSXWQ", 0, 2, 0xffffffffffff8080, 0xffffffffffff8080),
    E("PMOVSXDQ", 0, 2, 0xffffffff80808080, 0xffffffff80808080),
    E("PMOVZXBW", 0, 2, 0x0080008000800080, 0x0080008000800080),
    E("PMOVZXBD", 0, 2, 0x0000008000000080, 0x0000008000000080),
    E("PMOVZXBQ", 0, 2, 0x0000000000000080, 0x0000000000000080),
    E("PMOVZXWD", 0, 2, 0x0000808000008080, 0x0000808000008080),
    E("PMOVZXWQ", 0, 2, 0x0000000000008080, 0x0000000000008080),
    E("PMOVZXDQ", 0, 2, 0x0000000080808080, 0x0000000080808080),
    E("LODDQU", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("LODDQA", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("SHUFPS", 0, 2, 0x4020000040200000, 0xc0200000c0200000),
    E("SHUFPS", 27, 2, 0x0000000080000000, 0xc02000003fc00000),
    E("SHUFPS", 78, 2, 0x8000000000000000, 0x3fc00000c0200000),
    E("SHUFPS", 228, 2, 0xbfc0000040200000, 0x0000000040600000),
    E("SHUFPS", 165, 2, 0xbfc00000bfc00000, 0x4060000040600000),
    E("SHUFPD", 0, 2, 0x4004000000000000, 0xc00c000000000000),
    E("SHUFPD", 1, 2, 0xbff8000000000000, 0xc00c000000000000),
    E("SHUFPD", 2, 2, 0x4004000000000000, 0x4004000000000000),
    E("SHUFPD", 3, 2, 0xbff8000000000000, 0x4004000000000000),
    E("BLENDPS", 0, 2, 0xbfc0000040200000, 0x8000000000000000),
    E("BLENDPS", 5, 2, 0xbfc00000c0200000, 0x8000000040600000),
    E("BLENDPS", 10, 2, 0x3fc0000040200000, 0x0000000000000000),
    E("BLENDPS", 15, 2, 0x3fc00000c0200000, 0x0000000040600000),
    E("BLENDPD", 0, 2, 0x4004000000000000, 0xbff8000000000000),
    E("BLENDPD", 1, 2, 0xc00c000000000000, 0xbff8000000000000),
    E("BLENDPD", 2, 2, 0x4004000000000000, 0x4004000000000000),
    E("BLENDPD", 3, 2, 0xc00c000000000000, 0x4004000000000000),
    E("CMPPS", 0, 2, 0x0000000000000000, 0xffffffff00000000),
    E("CMPPS", 1, 2, 0xffffffff00000000, 0x00000000ffffffff),
    E("CMPPS", 2, 2, 0xffffffff00000000, 0xffffffffffffffff),
    E("CMPPS", 3, 2, 0x0000000000000000, 0x0000000000000000),
    E("CMPPS", 4, 2, 0xffffffffffffffff, 0x00000000ffffffff),
    E("CMPPS", 5, 2, 0x00000000ffffffff, 0xffffffff00000000),
    E("CMPPS", 6, 2, 0x00000000ffffffff, 0x0000000000000000),
    E("CMPPS", 7, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 0, 2, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 1, 2, 0x0000000000000000, 0xffffffffffffffff),
    E("CMPPD", 2, 2, 0x0000000000000000, 0xffffffffffffffff),
    E("CMPPD", 3, 2, 0x0000000000000000, 0x0000000000000000),
    E("CMPPD", 4, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPPD", 5, 2, 0xffffffffffffffff, 0x0000000000000000),
    E("CMPPD", 6, 2, 0xffffffffffffffff, 0x0000000000000000),
    E("CMPPD", 7, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("CMPSS", 0, 2, 0xbfc0000000000000, 0x8000000000000000),
    E("CMPSS", 1, 2, 0xbfc0000000000000, 0x8000000000000000),
    E("CMPSS", 2, 2, 0xbfc0000000000000, 0x8000000000000000),
    E("CMPSS", 3, 2, 0xbfc0000000000000, 0x8000000000000000),
    E("CMPSS", 4, 2, 0xbfc00000ffffffff, 0x8000000000000000),
    E("CMPSS", 5, 2, 0xbfc00000ffffffff, 0x8000000000000000),
    E("CMPSS", 6, 2, 0xbfc00000ffffffff, 0x8000000000000000),
    E("CMPSS", 7, 2, 0xbfc00000ffffffff, 0x8000000000000000),
    E("CMPSD", 0, 2, 0x0000000000000000, 0xbff8000000000000),
    E("CMPSD", 1, 2, 0x0000000000000000, 0xbff8000000000000),
    E("CMPSD", 2, 2, 0x0000000000000000, 0xbff8000000000000),
    E("CMPSD", 3, 2, 0x0000000000000000, 0xbff8000000000000),
    E("CMPSD", 4, 2, 0xffffffffffffffff, 0xbff8000000000000),
    E("CMPSD", 5, 2, 0xffffffffffffffff, 0xbff8000000000000),
    E("CMPSD", 6, 2, 0xffffffffffffffff, 0xbff8000000000000),
    E("CMPSD", 7, 2, 0xffffffffffffffff, 0xbff8000000000000),
    E("DPPS", 255, 2, 0xc1080000c1080000, 0xc1080000c1080000),
    E("DPPS", 113, 2, 0x00000000c1080000, 0x0000000000000000),
    E("DPPS", 241, 2, 0x00000000c1080000, 0x0000000000000000),
    E("DPPS", 60, 2, 0x0000000000000000, 0xc1080000c1080000),
    E("DPPD", 51, 2, 0xc029000000000000, 0xc029000000000000),
    E("DPPD", 49, 2, 0xc029000000000000, 0x0000000000000000),
    E("DPPD", 18, 2, 0x0000000000000000, 0xc021800000000000),
    E("ROUNDPS", 0, 2, 0x40000000c0000000, 0x0000000040800000),
    E("ROUNDPS", 1, 2, 0x3f800000c0400000, 0x0000000040400000),
    E("ROUNDPS", 2, 2, 0x40000000c0000000, 0x0000000040800000),
    E("ROUNDPS", 3, 2, 0x3f800000c0000000, 0x0000000040400000),
    E("ROUNDPD", 0, 2, 0xc010000000000000, 0x4000000000000000),
    E("ROUNDPD", 1, 2, 0xc010000000000000, 0x4000000000000000),
    E("ROUNDPD", 2, 2, 0xc008000000000000, 0x4008000000000000),
    E("ROUNDPD", 3, 2, 0xc008000000000000, 0x4000000000000000),
    E("ROUNDSS", 0, 2, 0xbfc00000c0000000, 0x8000000000000000),
    E("ROUNDSS", 1, 2, 0xbfc00000c0400000, 0x8000000000000000),
    E("ROUNDSS", 2, 2, 0xbfc00000c0000000, 0x8000000000000000),
    E("ROUNDSS", 3, 2, 0xbfc00000c0000000, 0x8000000000000000),
    E("ROUNDSD", 0, 2, 0xc010000000000000, 0xbff8000000000000),
    E("ROUNDSD", 1, 2, 0xc010000000000000, 0xbff8000000000000),
    E("ROUNDSD", 2, 2, 0xc008000000000000, 0xbff8000000000000),
    E("ROUNDSD", 3, 2, 0xc008000000000000, 0xbff8000000000000),
    E("INSERTPS", 0, 2, 0xbfc00000c0200000, 0x8000000000000000),
    E("INSERTPS", 16, 2, 0xc020000040200000, 0x8000000000000000),
    E("INSERTPS", 78, 2, 0x000000003fc00000, 0x0000000000000000),
    E("INSERTPS", 147, 2, 0x0000000000000000, 0x8000000000000000),
    E("INSERTPS", 197, 2, 0xbfc0000000000000, 0x8000000000000000),
    E("INSERTPS", 15, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSHUFD", 0, 2, 0xb37cff7fb37cff7f, 0xb37cff7fb37cff7f),
    E("PSHUFD", 27, 2, 0xe6af6e2d5dd2044c, 0xb37cff7facea5f5e),
    E("PSHUFD", 78, 2, 0x5dd2044ce6af6e2d, 0xacea5f5eb37cff7f),
    E("PSHUFD", 228, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PSHUFLW", 27, 2, 0xff7fb37c5f5eacea, 0x5dd2044ce6af6e2d),
    E("PSHUFLW", 228, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PSHUFLW", 85, 2, 0xb37cb37cb37cb37c, 0x5dd2044ce6af6e2d),
    E("PSHUFHW", 27, 2, 0xacea5f5eb37cff7f, 0x6e2de6af044c5dd2),
    E("PSHUFHW", 228, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PSHUFHW", 85, 2, 0xacea5f5eb37cff7f, 0xe6afe6afe6afe6af),
    E("PALIGNR", 0, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PALIGNR", 1, 2, 0x2dacea5f5eb37cff, 0x805dd2044ce6af6e),
    E("PALIGNR", 4, 2, 0xe6af6e2dacea5f5e, 0x808080805dd2044c),
    E("PALIGNR", 8, 2, 0x5dd2044ce6af6e2d, 0x8080808080808080),
    E("PALIGNR", 15, 2, 0x808080808080805d, 0x8080808080808080),
    E("PALIGNR", 16, 2, 0x8080808080808080, 0x8080808080808080),
    E("PALIGNR", 20, 2, 0x8080808080808080, 0x0000000080808080),
    E("PALIGNR", 32, 2, 0x0000000000000000, 0x0000000000000000),
    E("PBLENDW", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PBLENDW", 15, 2, 0xacea5f5eb37cff7f, 0x8080808080808080),
    E("PBLENDW", 165, 2, 0x80805f5e8080ff7f, 0x5dd28080e6af8080),
    E("PBLENDW", 255, 2, 0xacea5f5eb37cff7f, 0x5dd2044ce6af6e2d),
    E("PSLLWi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSLLWi", 1, 2, 0x0100010001000100, 0x0100010001000100),
    E("PSLLWi", 15, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLWi", 16, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLDi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSLLDi", 3, 2, 0x0404040004040400, 0x0404040004040400),
    E("PSLLDi", 31, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLDi", 32, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLQi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSLLQi", 5, 2, 0x1010101010101000, 0x1010101010101000),
    E("PSLLQi", 63, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSLLQi", 64, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLWi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRLWi", 1, 2, 0x4040404040404040, 0x4040404040404040),
    E("PSRLWi", 15, 2, 0x0001000100010001, 0x0001000100010001),
    E("PSRLWi", 16, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRLDi", 3, 2, 0x1010101010101010, 0x1010101010101010),
    E("PSRLDi", 31, 2, 0x0000000100000001, 0x0000000100000001),
    E("PSRLDi", 32, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLQi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRLQi", 5, 2, 0x0404040404040404, 0x0404040404040404),
    E("PSRLQi", 63, 2, 0x0000000000000001, 0x0000000000000001),
    E("PSRLQi", 64, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRAWi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRAWi", 1, 2, 0xc040c040c040c040, 0xc040c040c040c040),
    E("PSRAWi", 15, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("PSRAWi", 16, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("PSRADi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRADi", 3, 2, 0xf0101010f0101010, 0xf0101010f0101010),
    E("PSRADi", 31, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("PSRADi", 32, 2, 0xffffffffffffffff, 0xffffffffffffffff),
    E("PSLLDQi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSLLDQi", 1, 2, 0x8080808080808000, 0x8080808080808080),
    E("PSLLDQi", 7, 2, 0x8000000000000000, 0x8080808080808080),
    E("PSLLDQi", 15, 2, 0x0000000000000000, 0x8000000000000000),
    E("PSLLDQi", 16, 2, 0x0000000000000000, 0x0000000000000000),
    E("PSRLDQi", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("PSRLDQi", 1, 2, 0x8080808080808080, 0x0080808080808080),
    E("PSRLDQi", 7, 2, 0x8080808080808080, 0x0000000000000080),
    E("PSRLDQi", 15, 2, 0x0000000000000080, 0x0000000000000000),
    E("PSRLDQi", 16, 2, 0x0000000000000000, 0x0000000000000000),
    E("LODSS", 0, 2, 0x00000000bfc00000, 0x0000000000000000),
    E("LODSD", 0, 2, 0xbff8000000000000, 0x0000000000000000),
    E("STOUPS", 0, 2, 0x8080808080808080, 0x8080808080808080),
    E("STOSS", 0, 2, 0x0000000040200000, 0x0000000000000000),
    E("STOSD", 0, 2, 0x4004000000000000, 0x0000000000000000),
];
