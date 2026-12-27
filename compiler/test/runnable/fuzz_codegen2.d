// PERMUTE_ARGS: -O -inline -release
// Wrong code and compiler crashes that the first nightly run of random programs found, as in fuzz_codegen.d

import core.stdc.stdio : printf;

void check(T)(T a, T b, int line = __LINE__)
{
    if (a !is b)
    {
        printf("fuzz_codegen2.d(%d) fails\n", line);
        assert(0);
    }
}

// ---- an inlined call that was cast to int became the uint its function returns (not inlined by the front end)
int toInt(double x) { return x > -1e9 && x < 1e9 ? cast(int) x : 7; }
struct Mix
{
    uint a; short b; double c; uint d; ubyte e;
    uint sum() const { return a + b + toInt(c) + d + e; }
}
Mix mix(int x) { Mix s; s.b = cast(short)(x - 9); return s; }
struct Three { long a; ulong b; uint c; }
Three three(int x) { Three s; s.a = x * 6 + 6; return s; }
__gshared int[16] ints;
__gshared double quotient;
pragma(inline, false) ulong manyArgs(Three, int[], long, ubyte, ushort, ulong, uint, ushort, double, byte, uint, long)
{
    return 0;
}
T other(T)(T a, T b) { return cast(T)(b ? a : a ^ b); }
bool isPositive()
{
    Mix s = mix(0);
    quotient = cast(double) manyArgs(three(0), ints[0 .. $], 0, cast(ubyte) s.sum(), other!ushort(cast(ushort) toInt(0), 0), 0,
        cast(uint) manyArgs(three(0), ints[s.a % 2 .. $], 0, 0, cast(ushort) s.sum(), 0, cast(uint) toInt(0), 0, 0, 0, 0, 1),
        0, 0, cast(byte) s.sum(),
        cast(uint) manyArgs(three(0), ints[1 .. $], s.sum(), cast(ubyte) s.sum(), 0, 0, 0, 0, s.sum(), cast(byte) toInt(0), 0, 0),
        0) / cast(double) manyArgs(three(0), ints[0 .. $], 0, 1, 0, toInt(0), 0, 0, 0, 0, 0, 0);
    switch (s.sum())
    {
        default:
            if (0 < cast(int) s.sum())
                return true;
    }
    return false;
}

pragma(inline, false):

// ---- a sum compared with 0 by the flags of the addition, which are not those of a comparison if it overflows
int sumAbove(int a, int b) { return a + b > 0 ? 1 : 2; }
int sumNotAbove(long a, long b) { return a + b <= 0 ? 1 : 2; }
int assignedAbove(int a, int b) { int t; return (t = a + b) > 0 ? t : 7; }
int addedAbove(int* p, int b) { return (*p += b) > 0 ? 1 : 2; }

// ---- a zero extended value compared with 0 by the flags of the narrower one
uint same(uint x) { return x; }
int extendedBelow(uint a) { long t; return (t = same(a)) < 0 ? 1 : cast(int)(t >> 1); }

// ---- two sign extended bytes compared as unsigned ones
struct TwoBytes { ubyte a, b; ubyte sum() const { return cast(ubyte)(a + b); } }
uint byteAbove(TwoBytes p, long x) { if (cast(byte) p.sum() > 0) x = 0; return cast(uint) x; }
__gshared double[8] zeros = 0;
int bytesOrdered(ubyte b, int i, int f)
{
    return cast(byte)(125 + (zeros[i % 8] < zeros[7] ? 0 : cast(byte) 15)) <= cast(byte)(b ^ 0) ? 0 : f;
}

// ---- the unsigned type of a quotient lost
int quotients(long a, long b) { return a / 6 < cast(ulong)(b / 9) ? 1 : 2; }
int quotientTwice(long a) { return cast(ulong)(a / 6) / 5 < 7 ? 1 : 2; }

// ---- an index kept in an XMM register, with a floating point register variable
void squares(double* qd, int* p, int* q, int n, double* pd)
{
    double x = pd[5];
    foreach (i; 0 .. n) p[3 + i] = q[5 + i] * q[5 + i];
    qd[0] = x;
}

// ---- !x as an arm of ?: tested as x
bool notArm(int c, int b) { return !(c ? !b : 3); }
__gshared bool stored;
void notArmStored(int c, int b) { stored = !(c ? !b : 3); }
void notArms(int c, bool b) { stored = !cast(bool)(c ? !b : b); }
int notArmIf(int c, int b) { if (c ? !b : 3) return 5; return 6; }

// ---- a test decided by a branch that goes nowhere
T secondOr(T)(T a, T b) { return b ? a : b; }
__gshared double seventyEight = 78;
OneDouble oneDouble(int x) { return OneDouble(x); }
pragma(inline) extern(C) ushort branchNowhere(short p0, long p1, long p3, OneDouble p6, long p7)
{
    const double t = p0 <= 0 && seventyEight != zeros[cast(size_t) p7 % 8];
    zeros[ints[cast(size_t)(p1 % 16)] % 8] = t;
    p7 = 0 > (0 == toInt(p6.a) ? secondOr!byte(1, cast(byte) p0) : 0) ? 0 : 0;
    return cast(ushort) toInt(p6.a);
}
void branchesNowhere(int n)
{
    foreach (i; 0 .. n)
    {
        const r = branchNowhere(cast(short)(i * 159), 0, 0, oneDouble(i), 0);
        check(r, cast(ushort) i);
    }
    zeros[0] = 0;
}

// ---- a guarded division moved out of a loop
int guardedDivision(int* p, int n, int a, int b) { int s; foreach (i; 0 .. n) if (p[i] > 2) s += a / b; return s; }
int divisionInLoop(int* p, int n, int a, int b) { int s; foreach (i; 0 .. n) s += a / b + p[i]; return s; }
uint guardedRemainder(uint* p, int n, uint a, uint b)
{
    uint s;
    foreach (i; 0 .. n) { if (b != 0) s += a % b * p[i]; else s += p[i]; }
    return s;
}

// ---- a constant passed as a struct and as a number, shared
struct OneDouble { double a; }
struct OneLong { long a; }
struct TwoFloats { float a, b; }
extern(C) long number(ubyte a, long b, long c) { return a * 100 + b * 10 + c; }
extern(C) long structs(long b, OneLong u, OneDouble d, TwoFloats f, long c)
{
    return b * 10 + c + u.a * 1000 + cast(long)(d.a * 7) + cast(long)(f.a + f.b);
}
extern(C) long structAndNumber(OneDouble d, long c, OneDouble e, OneLong l) { return cast(long)(d.a + e.a * 3) + c * 5 + l.a; }
long sharedConstants()
{
    long n = 0; OneDouble d = OneDouble(0); OneLong l = OneLong(0); TwoFloats f = TwoFloats(0, 0);
    return number(3, structs(2, l, d, f, l.a), l.a) + structAndNumber(d, l.a, d, l) + structAndNumber(d, n, OneDouble(0), OneLong(n));
}
long sharedConstants2()
{
    OneDouble d = OneDouble(2); OneLong l = OneLong(5); TwoFloats f = TwoFloats(0, 0);
    return number(3, structs(2, l, d, f, l.a), l.a) + structAndNumber(d, l.a, d, l) +
        number(1, structAndNumber(d, *cast(long*) &d, d, OneLong(*cast(long*) &d)), *cast(long*) &d);
}

// ---- more registers saved around calls than a load or store can address directly
int one(int x) { return x & 1; }
int savesFarApart(int* p) { int t = 1; static foreach (i; 0 .. 4200) t += p[1] * t + one(t); return t; }

// ---- a parameter on the stack, assigned before it is read, sharing a register with another parameter
__gshared int[16] marked; __gshared ulong source = 11, seen;
struct Counts { float f; ~this() { seen += cast(int) f; } }
void see(ref ulong x) { seen += x; }
long deadStackParam(ulong a, ulong b, ulong dead, ulong c, ref ulong d, ulong e, ulong f, ulong g, ubyte index, ulong h, ulong i, ulong j)
{
    marked[index % 16] = 5;
    auto counts = Counts(3);
    foreach (k; 0 .. 3) { see(source); dead = source; }
    see(d);
    return 7;
}

void main()
{
    check(isPositive(), false);
    check(sumAbove(int.max, 1), 2); check(sumNotAbove(long.max, 1), 1); check(assignedAbove(int.max, 1), 7);
    int x = int.max; check(addedAbove(&x, 1), 2);
    check(extendedBelow(0x9000_0000), 0x4800_0000);
    check(byteAbove(TwoBytes(213, 139), 1), 0); check(byteAbove(TwoBytes(213, 200), 1), 1);
    check(bytesOrdered(200, 0, 9), 0); check(bytesOrdered(0, 0, 9), 0);
    check(quotients(-72, -2), 2); check(quotientTwice(-72), 2);
    int[8] sq = [1, 2, 3, 4, 5, 6, 7, 8]; int[8] to; double[6] ds = 2.5; double r;
    squares(&r, &to[0], &sq[0], 3, &ds[0]);
    check(r, 2.5); check(to[3], 36); check(to[4], 49); check(to[5], 64);
    check(notArm(1, 0), false); check(notArm(1, 5), true); check(notArm(0, 5), false);
    notArmStored(1, 0); check(stored, false); notArmStored(1, 5); check(stored, true);
    notArms(1, false); check(stored, false); notArms(0, false); check(stored, true);
    check(notArmIf(1, 0), 5); check(notArmIf(1, 2), 6);
    branchesNowhere(4);
    int[4] v = [1, 2, 0, -1];
    check(guardedDivision(&v[0], 4, 7, 0), 0); check(guardedRemainder(cast(uint*) &v[0], 3, 7, 0), 3U);
    check(divisionInLoop(&v[0], 0, 1, 0), 0); check(divisionInLoop(&v[0], 4, 9, 2), 18);
    check(sharedConstants(), 500L); check(sharedConstants2(), 4611686018427438817L);
    int three = 3, t = 1;
    foreach (i; 0 .. 4200) t += three * t + one(t);
    int[2] ps = [0, 3];
    check(savesFarApart(&ps[0]), t);
    ulong ten = 10;
    foreach (ubyte i; 0 .. 16) { deadStackParam(1, 2, 3, 4, ten, 6, 7, 8, i, 1, 2, 3); check(marked[i], 5); }
    check(seen, 16 * (3 * 11 + 10 + 3UL));
}
