/*
PERMUTE_ARGS: -O -inline -release
*/
// Aggregates of floats and doubles in registers: passed, returned, copied, built from and taken apart into fields

struct F1 { float a; }
struct F2 { float a, b; }
struct F3 { float a, b, c; }
struct F4 { float a, b, c, d; }
struct F5 { float a, b, c, d, e; }
struct D1 { double a; }
struct D2 { double a, b; }
struct DF { double a; float b; }
struct FFD { float a, b; double c; }
struct FI { float a; int b; }
struct FFI { float a, b; int c; }
struct IIF { int a, b; float c; }
struct FFII { float a, b; int c, d; }
struct FFL { float a, b; long c; }
struct LFF { long a; float b, c; }
struct Nest { F2 p, q; }
struct Arr2 { float[2] v; }
struct Arr3 { float[3] v; }
struct Arr4 { float[4] v; }
struct Pad { float a; align(8) float b; }
union U { double d; F2 f; }

pragma(inline, false) void clobber() { static __gshared int n; n++; }

double sum(T)(auto ref const T t)
{
    static if (is(T == struct))
    {
        double r = 0;
        foreach (ref m; t.tupleof) r = r * 3 + sum(m);
        return r;
    }
    else static if (is(T == union)) return t.d;
    else static if (is(T : E[n], E, size_t n))
    {
        double r = 0;
        foreach (ref m; t) r = r * 3 + m;
        return r;
    }
    else return t;
}

void fill(T)(ref T t, ref int k)
{
    static if (is(T == struct)) { foreach (ref m; t.tupleof) fill(m, k); }
    else static if (is(T == union)) t.d = k++;
    else static if (is(T : E[n], E, size_t n)) { foreach (ref m; t) m = k++; }
    else t = cast(T)k++;
}

T make(T)(int k) { T t; fill(t, k); return t; }
pragma(inline, false) T makeN(T)(int k) { T t; fill(t, k); return t; }

pragma(inline, false) double takeN(T)(T t) { return sum(t); }
double take(T)(T t) { return sum(t); }

pragma(inline, false) T passN(T)(T t) { return t; }
T pass(T)(T t) { return t; }

// after other arguments, and with too many of them for the registers
pragma(inline, false) double manyN(T)(int i, double d, T a, float f, T b, T c, T e, T g, long l)
{
    return i + d * 2 + sum(a) * 3 + f * 4 + sum(b) * 5 + sum(c) * 7 + sum(e) * 11 + sum(g) * 13 + l;
}

// changed in a loop, chosen by a condition, stored whole and in part
pragma(inline, false) T loopN(T)(T t, int n, T* arr)
{
    T best = t;
    foreach (i; 0 .. n)
    {
        T u = i & 1 ? passN(t) : arr[i];
        int k = i;
        if (i % 3 == 0) fill(u, k);
        if (sum(u) > sum(best)) best = u;
        arr[i] = best;
        t = arr[n - 1 - i];
    }
    return best;
}

struct M(T)
{
    T t;
    T get() const { return t; }
    void set(T x) { t = x; }
    T swap(T x) { auto y = t; t = x; return y; }
}

void check(T)()
{
    T a = make!T(1), b = makeN!T(1), c;
    assert(sum(a) == sum(b));
    assert(take(a) == takeN(a) && takeN(b) == sum(a));
    c = passN(a); assert(sum(c) == sum(a));
    c = pass(makeN!T(5)); assert(sum(c) == sum(make!T(5)));
    c = passN(pass(passN(make!T(9)))); assert(sum(c) == sum(makeN!T(9)));
    const s = sum(a), s2 = sum(make!T(20));
    assert(manyN(1, 2.0, a, 3.0f, b, make!T(20), a, makeN!T(20), 7L) == 1 + 4 + s * 3 + 12 + s * 5 + s2 * 7 + s * 11 + s2 * 13 + 7);

    T[8] arr;
    foreach (i, ref x; arr) x = makeN!T(cast(int)(i * 7 % 5));
    T[8] arr2 = arr;
    const l = loopN(a, 8, arr.ptr);
    // the same, by hand
    T t = a, best = a;
    foreach (i; 0 .. 8)
    {
        T u;
        if (i & 1) u = t; else u = arr2[i];
        if (i % 3 == 0) u = makeN!T(i);
        if (takeN(u) > takeN(best)) best = u;
        arr2[i] = best;
        clobber();
        t = arr2[7 - i];
    }
    assert(sum(l) == sum(best));
    foreach (i; 0 .. 8) assert(sum(arr[i]) == sum(arr2[i]));

    M!T m;
    m.set(a); assert(sum(m.get()) == s);
    const o = m.swap(makeN!T(20)); assert(sum(o) == s && sum(m.t) == s2);
    auto p = new M!T(a);
    clobber();
    p.set(passN(p.swap(makeN!T(20))));
    assert(sum(p.get()) == s);
}

struct Vec3
{
    float x = 0, y = 0, z = 0;
    Vec3 opBinary(string op)(Vec3 o) const { return Vec3(mixin("x" ~ op ~ "o.x"), mixin("y" ~ op ~ "o.y"), mixin("z" ~ op ~ "o.z")); }
    Vec3 opBinary(string op : "*")(float s) const { return Vec3(x * s, y * s, z * s); }
    ref Vec3 opOpAssign(string op)(Vec3 o) { mixin("x" ~ op ~ "=o.x;y" ~ op ~ "=o.y;z" ~ op ~ "=o.z;"); return this; }
}
float dot(Vec3 a, Vec3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
Vec3 cross(Vec3 a, Vec3 b) { return Vec3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x); }

pragma(inline, false) Vec3 walk(Vec3 p, Vec3 v, int n)
{
    foreach (i; 0 .. n)
    {
        if (i % 5 == 4) v = passN(v) * 0.5f + Vec3(1, 0, -1);
        p += v * 2;
        v = v - cross(p, Vec3(0, 0, 0.25f));
        if (dot(p, p) > 1000) p = Vec3(p.z, p.x, 1);
    }
    return p;
}

void testVec()
{
    // small binary fractions: every intermediate value is exact or rounded once, the same with any code
    const r = walk(Vec3(1, 2, 3), Vec3(0.5f, -0.25f, 1), 6);
    float px = 1, py = 2, pz = 3, vx = 0.5f, vy = -0.25f, vz = 1;
    foreach (i; 0 .. 6)
    {
        if (i % 5 == 4) { vx = vx * 0.5f + 1; vy = vy * 0.5f; vz = vz * 0.5f - 1; }
        clobber();
        px += vx * 2; py += vy * 2; pz += vz * 2;
        vx -= py * 0.25f; vy -= -(px * 0.25f);
        clobber();
        if (px * px + py * py + pz * pz > 1000) { const t = px; px = pz; py = t; pz = 1; }
    }
    assert(r.x == px && r.y == py && r.z == pz);
}

// the halves of a double through a union
pragma(inline, false) double join(F2 f) { U u; u.f = f; return u.d; }
pragma(inline, false) F2 split(double d) { U u; u.d = d; return u.f; }
pragma(inline, false) float upper(double d) { U u; u.d = d; u.f.a = 3; return u.f.b + u.f.a; }

void testUnion()
{
    const f = split(join(F2(1.5f, -2.25f)));
    assert(f.a == 1.5f && f.b == -2.25f);
    assert(split(3.0).b == 2.125f && split(3.0).a == 0);
    assert(upper(3.0) == 5.125f);
}

void main()
{
    alias AliasSeq(T...) = T;
    foreach (T; AliasSeq!(F1, F2, F3, F4, F5, D1, D2, DF, FFD, FI, FFI, IIF, FFII, FFL, LFF, Nest, Arr2, Arr3, Arr4, Pad,
        float[2], float[3], float[4], double[2]))
        check!T();
    testVec();
    testUnion();
}
