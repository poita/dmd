/// std.algorithm / std.range pipelines over arrays: map, filter, iota, chunks, uniq, sort
import bench;
import std.algorithm, std.range;
nothrow @nogc:
enum N = 50_000;
__gshared int[] a, t;
extern(C) void setup() { Rng r; a = array!int(N); t = array!int(N); foreach (ref x; a) x = r.below(1000) - 300; }

ulong pipelines(int[] a)
{
    ulong h;
    h += a.filter!(x => x > 7).map!(x => cast(long)x * x).sum;
    h ^= iota(0, N).map!(i => i * 5).filter!(i => i % 3 == 0).sum;
    h += a.map!(x => x ^ 21).filter!(x => x & 1).count;
    h += a.chunks(16).map!(c => c.maxElement).sum;
    h = h * 31 + a.count!(x => x == 17);
    h = h * 31 + a.stride(3).map!(x => x + 1).filter!(x => x > 100).fold!((p, q) => p + q)(0);
    return h;
}

extern(C) ulong kernel()
{
    ulong h;
    foreach (k; 0 .. 5) h = h * 31 + pipelines(a);
    t[] = a[];
    sort(t);
    h = h * 31 + t[N / 2] + t.uniq.count;
    return h;
}
