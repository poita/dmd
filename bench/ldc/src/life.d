/// game of life on a byte grid: 2D indexing, neighbour sums
import bench;
nothrow @nogc:
enum W = 256, H = 256;
__gshared ubyte[] a, b, init;
extern(C) void setup() { Rng r; a = array!ubyte(W * H); b = array!ubyte(W * H); init = array!ubyte(W * H); foreach (ref x; init) x = r.below(100) < 35; }
void step(const ubyte[] a, ubyte[] b) @safe
{
    foreach (y; 1 .. H - 1)
        foreach (x; 1 .. W - 1)
        {
            const i = y * W + x;
            const n = a[i - W - 1] + a[i - W] + a[i - W + 1] + a[i - 1] + a[i + 1] + a[i + W - 1] + a[i + W] + a[i + W + 1];
            b[i] = n == 3 || (n == 2 && a[i]);
        }
}
extern(C) ulong kernel()
{
    a[] = init[]; b[] = 0;
    foreach (i; 0 .. 15) { step(a, b); step(b, a); }
    ulong h;
    foreach (i, x; a) if (x) h = h * 31 + i;
    return h;
}
