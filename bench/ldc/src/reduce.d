/// integer reductions and maps over arrays (vectorisable): sum, min/max, count, saxpy on ints
import bench;
nothrow @nogc:
enum N = 8192;
__gshared int[] a, b; __gshared ubyte[] c;
extern(C) void setup() { Rng r; a = array!int(N); b = array!int(N); c = array!ubyte(N); foreach (i; 0 .. N) { a[i] = cast(int)r.next(); c[i] = cast(ubyte)r.next(); } }
int sum(const int[] a) @safe { int s; foreach (x; a) s += x; return s; }
int maxv(const int[] a) @safe { int s = int.min; foreach (x; a) if (x > s) s = x; return s; }
size_t count(const ubyte[] a, ubyte v) @safe { size_t n; foreach (x; a) n += x == v; return n; }
void saxpy(int[] d, const int[] s, int k) @safe { foreach (i, ref x; d) x += s[i] * k; }
extern(C) ulong kernel()
{
    ulong h;
    b[] = 0;
    foreach (k; 0 .. 200) { saxpy(b, a, k); h = h * 31 + sum(b) + maxv(b) + count(c, cast(ubyte)k); }
    return h;
}
