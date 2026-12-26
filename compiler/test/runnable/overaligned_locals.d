// Locals aligned beyond the 16 byte stack alignment, next to parameters and calls.
struct A64 { align(64) int[4] v; }
struct A32 { align(32) double d; }

__gshared size_t seen;

pragma(inline, false) void touch(void* p) { seen = cast(size_t) p; }

pragma(inline, false)
long f(long a, long b, long c, long d, long e, long g, long h, long i, long j, long k)
{
    A64 x;
    A32 y;
    int small = 7;
    assert((cast(size_t) &x) % 64 == 0);
    assert((cast(size_t) &y) % 32 == 0);
    x.v[] = 3;
    y.d = 2.5;
    touch(&x);
    touch(&y);
    touch(&small);
    return a + b + c + d + e + g + h + i + j + k + x.v[2] + cast(long) y.d + small;
}

pragma(inline, false) long outer(int depth)
{
    A64 z;
    assert((cast(size_t) &z) % 64 == 0);
    z.v[0] = depth;
    return depth ? outer(depth - 1) + z.v[0] : f(1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
}

pragma(inline, false) long nested(long p, long q)
{
    A64 x;
    x.v[] = 5;
    long local = 11;
    long inner(long r)
    {
        assert((cast(size_t) &x) % 64 == 0);
        return x.v[1] + local + p + q + r;
    }
    return inner(100);
}

// an exception that passes a frame with an overaligned local, whose saved registers the unwinder has to find
pragma(inline, false) int id(int x) { return x; }
pragma(inline, false) void thrower(int x) { if (x) throw new Exception("x"); }
struct Count { int* p; ~this() { ++*p; } }

pragma(inline, false) int through(int a, int b, int c, int d, int e, int* count)
{
    A64 w;
    auto n = Count(count);
    w.v[0] = a;
    w.v[1] = b;
    int* p = &w.v[a & 1];
    int s;
    foreach (i; 0 .. 3) s += id(a) + id(b) * c + id(d) * e + *p;
    thrower(s);
    return s + a + b + c + d + e + w.v[2];
}

pragma(inline, false) int caller(int a, int b, int c, int d, int e)
{
    int s, count;
    foreach (i; 0 .. 4)
    {
        a += id(i); b ^= id(a); c -= id(b); d += id(c); e ^= id(d);
        try s += through(a, b, c, d, e, &count);
        catch (Exception) s ^= id(3);
        s += a * 3 + b * 5 + c * 7 + d * 11 + e * 13;
    }
    return s * 10 + count;
}

// with the stack at each multiple of 16
pragma(inline, false) void deep(int n)
{
    ubyte[24] z;
    z[n] = 1;
    if (n) deep(n - 1);
    else assert(caller(1, 2, 3, 4, 5) == 794);
    id(z[1]);
}

void main()
{
    assert(nested(1000, 2000) == 5 + 11 + 1000 + 2000 + 100);
    assert(f(1, 2, 3, 4, 5, 6, 7, 8, 9, 10) == 55 + 3 + 2 + 7);
    assert(outer(3) == 55 + 12 + 6);
    try
    {
        A64 w;
        assert((cast(size_t) &w) % 64 == 0);
        throw new Exception("x");
    }
    catch (Exception) {}
    foreach (n; 0 .. 5) deep(n);
}
