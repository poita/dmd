/// multi-precision multiply and divide: 32x32->64 with carries
import bench;
nothrow @nogc:
enum N = 256;
__gshared uint[] a, b, c;
extern(C) void setup() { Rng r; a = array!uint(N); b = array!uint(N); c = array!uint(2 * N); foreach (i; 0 .. N) { a[i] = cast(uint)r.next(); b[i] = cast(uint)r.next(); } }
void mul(uint[] r, const uint[] a, const uint[] b) @safe
{
    r[] = 0;
    foreach (i, x; a)
    {
        ulong carry;
        foreach (j, y; b) { const t = cast(ulong)x * y + r[i + j] + carry; r[i + j] = cast(uint)t; carry = t >> 32; }
        r[i + b.length] = cast(uint)carry;
    }
}
uint divSmall(uint[] a, uint d) @safe { ulong rem; foreach_reverse (ref x; a) { const t = rem << 32 | x; x = cast(uint)(t / d); rem = t % d; } return cast(uint)rem; }
extern(C) ulong kernel()
{
    ulong h;
    foreach (uint k; 0 .. 40) { a[0] = k * 0x9E3779B1; mul(c, a, b); foreach (q; 0 .. 4) h = h * 31 + divSmall(c, 1_000_000_007); }
    return h;
}
