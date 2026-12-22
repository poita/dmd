/// histogram, prefix sums and radix sort of 32-bit keys
import bench;
nothrow @nogc:
enum N = 100_000;
__gshared uint[] src, a, b;
extern(C) void setup() { Rng r; src = array!uint(N); a = array!uint(N); b = array!uint(N); foreach (ref x; src) x = cast(uint)r.next(); }
void radix(uint[] a, uint[] b) @safe
{
    foreach (pass; 0 .. 4)
    {
        const sh = pass * 8;
        uint[256] n;
        foreach (x; a) n[x >> sh & 255]++;
        uint s;
        foreach (ref x; n) { const t = x; x = s; s += t; }
        foreach (x; a) b[n[x >> sh & 255]++] = x;
        auto t = a; a = b; b = t;
    }
}
extern(C) ulong kernel()
{
    a[] = src[];
    foreach (k; 0 .. 3) { a[k] ^= k; radix(a, b); }
    ulong h; foreach (x; a) h = h * 31 + x;
    return h;
}
