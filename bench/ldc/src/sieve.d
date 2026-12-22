/// sieve of Eratosthenes on a byte array, then count
import bench;
nothrow @nogc:
enum N = 1_000_000;
__gshared bool[] comp;
extern(C) void setup() { comp = array!bool(N); }
extern(C) ulong kernel()
{
    auto c = comp;
    c[] = false;
    for (size_t i = 2; i * i < c.length; i++)
        if (!c[i]) for (size_t j = i * i; j < c.length; j += i) c[j] = true;
    ulong n, last;
    foreach (i; 2 .. c.length) if (!c[i]) { n++; last = i; }
    return n * 10_000_000 + last;
}
