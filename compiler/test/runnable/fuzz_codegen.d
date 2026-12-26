// PERMUTE_ARGS: -O -inline -release
// Wrong code and compiler crashes that random programs found, in the x86-64, AArch64 and kernel code generators

import core.stdc.stdio : printf;

void check(T)(T a, T b, int line = __LINE__)
{
    if (a !is b)
    {
        printf("fuzz_codegen.d(%d) fails\n", line);
        assert(0);
    }
}

pragma(inline, false):

__gshared int g = 1;
__gshared long gl = 88;
__gshared double gd = -16.5;

// ---- f() | -1 dropped the side effects of f(), -O
ushort clear(int) { int* p = &g; *p = 0; return 0; }
int orAll(int x) { long m = -1; return cast(int)(clear(x) | m); }

// ---- a 16 bit integer converted to double twice: endless recursion in the compiler
double shortTwice(short s, double t) { return (cast(double) s + t) * cast(double) s; }
double ushortTwice(ushort s, double t) { return (cast(double) s + t) * cast(double) s; }
float shortTwiceF(short* s, float t) { return (cast(float) *s + t) * cast(float) *s; }
int takesTwo(float a, double b) { return cast(int)(a + b); }
int passTwice(short s) { return takesTwo(s, s); }

// ---- the result of a tail call was not widened, AArch64
int id(int x) { return x; }
byte idByte(int x) { return cast(byte) x; }
long widenInt(int x) { return id(x); }
long widenByte(int x) { return idByte(x); }
int byteToInt(int x) { return idByte(x); }
int byteToUbyte(int x) { return cast(ubyte) idByte(x); }
ulong intToUlong(int x) { return cast(uint) id(x); }

// ---- the compiler crashed on a pair of a negative constant and a computed value, AArch64
struct Mixed { int a; float b; int c; float d; }
Mixed mixed(int x) { Mixed s = void; s.a = 0; s.b = 0; s.c = -8; s.d = x; return s; }

// ---- the loop never ended: the carry of a byte counter was counted, AArch64 -O
int countDown()
{
    int s;
    foreach_reverse (ubyte i; 0 .. 17) s += id(i);
    return s;
}

// ---- op= with a condition on the right whose arm shares part of the address: compiler crash, AArch64
__gshared double[8] arr = 1;
void condShare(uint p) { arr[p % 8] += g < 100 ? arr[p % 8] : 1.0; }

// ---- 0.0 - 0.0 became -0.0, -O
double fromZero(double b) { return 0.0 - b; }
double doubled(double a, double b) { return a * 2 - b; }

// ---- int to ulong to double with the flags wanted as well: only 16 bits were extended, -O
int toInt(double x) { return x < 1e9 ? cast(int) x : 7; }
pragma(inline, true) int toIntI(double x) { return x < 1e9 ? cast(int) x : 7; }
double viaUlong() { return cast(double) cast(ulong) toIntI(gd); }

// ---- operands are evaluated left to right, also (c - x) + f() and -x + f(), -O
int setGl() { gl = 1; return 0; }
long minusCall() { return (1 - gl) + setGl(); }
long negCall() { return -gl + setGl(); }

// ---- narrow arguments on the stack
long many(int a, int b, int c, int d, int e, int f, int g, int h, short i, byte j, long k, ubyte l)
{
    return a + b + c + d + e + f + g + h + 100 * i + 1000 * j + 10_000 * k + 100_000 * l;
}

// ---- comparing narrow values changed the register variable they came from, AArch64 -O
__gshared int seen;
int byteLess(short a, short b, bool c)
{
    const r = c ? cast(byte) b < cast(byte) a : 0;
    seen = b;
    return r;
}

// ---- compiler crash: a struct for a general and a floating point register that goes on the stack, x86-64 -O
struct ByteFloats { ubyte a; float[2] f; }
pragma(inline, true) ByteFloats byteFloats(int x) { ByteFloats s = void; s.a = 0; foreach (i, ref y; s.f) y = cast(float) (x + i); return s; }
int onStack(float a, ubyte b, ByteFloats s, float c, long d, long e, ulong f, float g, ref ushort h, ref uint i, long j, ref int k) { return cast(int) s.f[1]; }
int viaStack()
{
    int r;
    foreach (int n; 0 .. 4) { ushort h; uint i; int k; r += onStack(0, 0, byteFloats(n), 0, 0, 0, 0, 0, h, i, 0, k); }
    return r;
}

// ---- functions so big that the arrays of the compiler move while it changes them, -O
string repeat()(string s, int n)
{
    if (!__ctfe) return null;
    string r;
    foreach (i; 0 .. n)
        foreach (c; s)
            if (c == '#') { if (i >= 100) r ~= cast(char)('0' + i / 100); if (i >= 10) r ~= cast(char)('0' + i / 10 % 10); r ~= cast(char)('0' + i % 10); }
            else r ~= c;
    return r;
}
__gshared ushort[16][16][70] grid;
void fillGrids() { mixin(repeat("foreach (i; 0 .. 16) foreach (j; 0 .. 16) grid[#][i][j] = j % 2 == 0 ? 430 + # : 25743;\n", 70)); }
struct Quad { int a, b, c, d; }
int manySlots(int x)
{
    mixin(repeat("Quad q#; q#.a = x; q#.b = x + #; q#.c = 1; q#.d = q#.a + q#.b;\n", 300));
    int s;
    mixin(repeat("s += q#.d - q#.a - q#.b + q#.c;\n", 300));
    return s;
}

// ---- x * 6 + 3 multiplied 32 bits only when x was in R13, x86-64
long ident(long x) { return x; }
long timesSix(long a, long b, long c, long d, long e)
{
    const v = ident(a), w = ident(b), x = ident(c), y = ident(d), z = ident(e);
    return ident(v * 6 + 3) + ident(w * 6 + 3) + ident(x * 6 + 3) + ident(y * 6 + 3) + ident(z * 6 + 3) + v + w + x + y + z;
}

// ---- a byte shifted by a variable count, with the byte registers taken by variables: no register for it, x86-64
__gshared int[16] counts = 2;
__gshared ubyte ub1 = 7, ub2 = 30;
int toIntInl(double x) { pragma(inline, true); return x > -1e9 && x < 1e9 ? cast(int) x : 7; }
T distance(T)(T a, T b) { pragma(inline, true); return cast(T)(a < b ? b - a : a ^ b); }
int byteShift(uint i, float f)
{
    ub1 = distance!byte(distance!byte(0, 1), cast(byte) toIntInl(f)) >= cast(byte)(1 << distance!int(0, counts[i % 16]))
        ? distance!ubyte(distance!ubyte(ub2, ub1), ub1) : cast(ubyte)(ub2 + 1);
    return ub1;
}

// ---- register V25 was taken for none, AArch64: ten doubles live in the loop
__gshared double[8] eight = [1, 2, 3, 4, 5, 6, 7, 8];
__gshared ulong bits;
ulong manyDoubles(int n, ulong c, float f)
{
    foreach_reverse (i; 0 .. 7)
    {
        foreach (x; eight[]) { bits = *cast(ulong*) &x * 0x100000001B3UL; bits ^= 29; }
        const double d = f;
        c = n ? cast(ulong) cast(short)(-d < 1e9 ? cast(int) d : 7) : cast(ulong) cast(int) c;
    }
    return c + bits;
}

// ---- a ulong that turns out to be constant, to float: called a function druntime does not have, x86-64
float zeroToFloat(ulong x) { return cast(float)((0UL & x) & 1023); }
real zeroToReal(ulong x) { return cast(real)((0UL & x) + 7); }

// ---- a choice of two long constants 2^31 or more apart: the difference was sign-extended, x86-64 -O
long farApart(int p) { return p ? 96L : 4294967227U; }
long farApart2(uint p, uint q) { return p < q ? 0xFFFF_FFFFL : 0x10; }

// Small static arrays and structs, AArch64: the result of a call as a branch of ?: crashed the compiler,
// and so did returning a one element array from a register. Copies of 3, 5, 6 and 7 bytes overwrote
// the bytes after them, for structs with a destructor also on x86-64.
struct Dtor(T, size_t N) { T[N] v; ~this() { } }

T[N] series(T, size_t N)(int k)
{
    T[N] r;
    foreach (i, ref x; r) x = cast(T)(k + i * 3);
    return r;
}

T[N] twos(T, size_t N)() { T[N] r = 2; return r; }

void isSeries(T, size_t N)(ref const T[N] a, int k, int step, int line = __LINE__)
{
    foreach (i, x; a) check(cast(int) x, cast(int)(k + i * step), line);
}

void copyTo(S)(S* d, S* s) { *d = *s; }

void smallAggregate(T, size_t N)(bool p, bool q, T[N]* other)
{
    const T[N] c = p ? series!(T, N)(4) : twos!(T, N)();
    isSeries!(T, N)(c, p ? 4 : 2, p ? 3 : 0);
    T[N] d = p ? (q ? series!(T, N)(7) : *other) : series!(T, N)(9);
    isSeries!(T, N)(d, p ? (q ? 7 : 3) : 9, p && !q ? 0 : 3);

    T[N][3] row = 9;
    row[1] = q ? series!(T, N)(11) : d;
    isSeries!(T, N)(row[0], 9, 0);              isSeries!(T, N)(row[2], 9, 0);
    copyTo(&row[1], other);
    isSeries!(T, N)(row[1], 3, 0);              isSeries!(T, N)(row[2], 9, 0);

    static struct Pair { Dtor!(T, N) s; T[N] after; }
    Pair pair;
    pair.after = 9;
    Dtor!(T, N) from;
    from.v = 5;
    copyTo(&pair.s, &from);
    isSeries!(T, N)(pair.s.v, 5, 0);            isSeries!(T, N)(pair.after, 9, 0);
}

void smallAggregates(T)()
{
    static foreach (N; [1, 2, 3, 4, 5, 7])
    {{
        T[N] other = 3;
        foreach (i; 0 .. 4) smallAggregate!(T, N)((i & 1) != 0, (i & 2) != 0, &other);
    }}
}

version (D_BetterC) { } else
{
    // alloca leaves the function to the old code generator
    import core.stdc.stdlib : alloca;
    __gshared int early;
    ulong[2] counters() { if (early) return [1UL, 2]; ulong[2] r; r[0] = 5; r[1] = 7; return r; }
    ulong withAlloca(bool perf, int n)
    {
        auto p = cast(ubyte*) alloca(n);
        p[0] = 1;
        const c = perf ? counters() : [0UL, 0UL];
        return c[0] * 10 + c[1] + p[0];
    }
}

// -(x + c) was turned into -x - c, which is 0 instead of -0 if x is -c
double negatedSum(double x) { return -(-1.5 + x); }
float negatedSum(float x) { return -(x + 1.5f); }

/* Kernel: the copy of a word from a variable to memory was done where the word is read, before
 * another read of what it overwrites
 */
alias Types(T...) = T;
alias SmallTypes = Types!(byte, short, int, long, float, double);
struct Pair(T) { T a = 1, b = 2; }
struct Holder(T) { T t; pragma(inline, true) T swap(T x) { auto y = t; t = x; return y; } }
void fill(ref double[2] r, double a) { foreach (i, ref x; r) x = a * (i + 1) + i; }
double[2] filled(double a) { double[2] r; fill(r, a); return r; }
Pair!T pairOf(T)(int k) { return Pair!T(cast(T) k, cast(T)(k + 1)); }
double weigh(ref const double[2] t) { return t[0] * 3 + t[1]; }
T weigh(T)(ref const Pair!T t) { return cast(T)(t.a * 3 + t.b); }
void swaps()
{
    double[2] a = filled(1);
    Holder!(double[2]) h;
    h.t = a;
    const o = h.swap(filled(20));
    check(weigh(o), 6.0);
    check(weigh(h.t), 101.0);
}
void swaps(T)(Pair!T* p, Pair!T* q)
{
    Holder!(Pair!T) h;
    h.t = *p;
    const o = h.swap(pairOf!T(20));
    check(weigh(o), cast(T) 5);
    check(weigh(h.t), cast(T) 81);
    auto t = *p; *p = *q; *q = t;
    check(weigh(*p), cast(T) 13);
    check(weigh(*q), cast(T) 5);
    check(cast(T)(t.b - t.a), cast(T) 1);
    auto u = *q; *q = h.swap(*p); *p = u;
    check(weigh(*p), cast(T) 5);
    check(weigh(*q), cast(T) 81);
    check(weigh(h.t), cast(T) 13);
}

// AArch64: the value to fill an array with was passed as the struct it is, in other registers
void filledWith(T)(Pair!T* p, int n)
{
    Pair!T c;
    Pair!T[2] e;
    auto t = c;
    c = e[1];
    e[n & 1] = t;
    check(c.a, cast(T) 1);
    check(weigh(e[n]), cast(T) 5);
    *p = e[0];
}

// Both branches the same call, the result unused: the compiler crashed at -O
void sameCall(int n) { int[5] a = n > 8 ? series!(int, 5)(15) : series!(int, 5)(15); }

// AArch64, kernel: two longs in one vector register, which a call keeps only the lower half of
__gshared int calls;
void count() { calls++; }
void busy(double* v)
{
    double a = v[0], b = v[1], c = v[2], d = v[3], e = v[4], f = v[5], g = v[6], h = v[7];
    foreach (i; 0 .. 3) { a += b; b += c; c += d; d += e; e += f; f += g; g += h; h += a; count(); }
    v[0] = a; v[1] = b; v[2] = c; v[3] = d; v[4] = e; v[5] = f; v[6] = g; v[7] = h;
}
void pairsAcrossCalls(long* p, long* r, long* q, double* v)
{
    const a = p[0], b = p[1], c = r[0], d = r[1];
    foreach (step; 0 .. 20)
    {
        if (step == 10) { q[0] = a; q[1] = b; q[2] = c; q[3] = d; }
        busy(v);
    }
}

// The kernel for AArch64 paired a load at the very start of the code with the one before it
int loadsFirst(int* p) { return *p; }

void main()
{
    orAll(3);                                   check(g, 0);

    check(shortTwice(-3, 1), 6.0);              check(ushortTwice(65535, 1), 4294901760.0);
    short s = -7;
    check(shortTwiceF(&s, 1), 42.0f);           check(passTwice(-4), -8);

    check(widenInt(-1), -1L);                   check(widenByte(-1), -1L);
    check(byteToInt(-1), -1);                   check(byteToUbyte(-1), 255);
    check(intToUlong(-1), 0xFFFF_FFFFUL);

    check(mixed(5), Mixed(0, 0, -8, 5));

    check(countDown(), 136);

    condShare(3);                               check(arr[3], 2.0);

    check(fromZero(0), 0.0);                    check(doubled(0, 0), 0.0);

    check(viaUlong(), cast(double)(ulong.max - 15));

    gl = 88; check(minusCall(), -87L);
    gl = 88; check(negCall(), -88L);

    check(many(1, 1, 1, 1, 1, 1, 1, 1, -2, -3, 4, 250), 25_036_808L);

    check(byteLess(0x101, 0x1F0, true), 1);     check(seen, 0x1F0);
    check(byteLess(5, 0x1F0, false), 0);        check(seen, 0x1F0);

    check(viaStack(), 10);

    fillGrids();
    foreach (n, ref t; grid)
        foreach (ref row; t)
            foreach (j, v; row) check(v, j % 2 == 0 ? cast(ushort)(430 + n) : cast(ushort) 25743);
    check(manySlots(7), 300);

    check(timesSix(-1, -2, -3, -4, -5), -90L);  check(timesSix(1L << 40, 0, 0, 0, 0), 7 * (1L << 40) + 15);
    check(timesSix(0, 0, 1L << 40, 0, 0), 7 * (1L << 40) + 15);

    check(byteShift(3, 9), 30);                 check(byteShift(3, 1), 31);

    double eighth = 8;
    check(manyDoubles(1, 5, -3), -3 + ((*cast(ulong*) &eighth * 0x100000001B3UL) ^ 29));

    check(zeroToFloat(3), 0.0f);                check(cast(double) zeroToReal(3), 7.0);

    check(farApart(0), 4294967227L);            check(farApart(1), 96L);
    check(farApart2(1, 2), 0xFFFF_FFFFL);       check(farApart2(2, 1), 16L);

    smallAggregates!ubyte();                    smallAggregates!ushort();
    smallAggregates!int();                      smallAggregates!ulong();
    smallAggregates!float();                    smallAggregates!double();
    version (D_BetterC) { } else
    {
        check(withAlloca(true, 9), 58UL);       check(withAlloca(false, 9), 1UL);
    }
    int one = 1;
    check(loadsFirst(&one), 1);

    sameCall(9);
    check(1 / negatedSum(1.5), -double.infinity);
    check(1 / negatedSum(-1.5f), -float.infinity);
    swaps();
    static foreach (T; SmallTypes)
    {{
        auto x = pairOf!T(1), y = pairOf!T(3);
        swaps!T(&x, &y);
        filledWith!T(&x, 0);
    }}
    long[4] from = [17, 18, 19, 20], to;
    double[8] doubles = 1;
    pairsAcrossCalls(&from[0], &from[2], &to[0], &doubles[0]);
    foreach (i, x; to) check(x, 17L + i);
}
