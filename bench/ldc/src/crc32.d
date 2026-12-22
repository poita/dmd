/// table-driven CRC-32 and Adler-32
import bench;
nothrow @nogc:
__gshared uint[256] table; __gshared ubyte[] data;
extern(C) void setup()
{
    foreach (uint i; 0 .. 256) { uint c = i; foreach (k; 0 .. 8) c = c & 1 ? 0xEDB88320 ^ (c >> 1) : c >> 1; table[i] = c; }
    Rng r; data = array!ubyte(1 << 20); foreach (ref x; data) x = cast(ubyte)r.next();
}
uint crc(const ubyte[] d, ref const uint[256] t) @safe { uint c = ~0; foreach (x; d) c = t[(c ^ x) & 0xFF] ^ (c >> 8); return ~c; }
uint adler(const ubyte[] d) @safe
{
    uint a = 1, b;
    for (size_t i = 0; i < d.length;)
    {
        const e = d.length - i > 5552 ? i + 5552 : d.length;
        foreach (x; d[i .. e]) { a += x; b += a; }
        a %= 65521; b %= 65521;
        i = e;
    }
    return b << 16 | a;
}
extern(C) ulong kernel() { return cast(ulong)crc(data, table) << 32 | adler(data); }
