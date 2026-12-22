/// XXH64 over long and short inputs: 64-bit multiplies, rotates, unaligned loads
import bench;
nothrow @nogc:

enum ulong P1 = 0x9E3779B185EBCA87, P2 = 0xC2B2AE3D27D4EB4F, P3 = 0x165667B19E3779F9, P4 = 0x85EBCA77C2B2AE63, P5 = 0x27D4EB2F165667C5;

ulong rotl(ulong x, int r) { return (x << r) | (x >> (64 - r)); }
ulong round(ulong acc, ulong v) { return rotl(acc + v * P2, 31) * P1; }
ulong merge(ulong h, ulong v) { return (h ^ round(0, v)) * P1 + P4; }

ulong xxh64(const(ubyte)[] d, ulong seed)
{
    auto p = d.ptr;
    const end = p + d.length;
    ulong h;
    if (d.length >= 32)
    {
        ulong v1 = seed + P1 + P2, v2 = seed + P2, v3 = seed, v4 = seed - P1;
        const limit = end - 32;
        do
        {
            v1 = round(v1, *cast(ulong*)p); v2 = round(v2, *cast(ulong*)(p + 8));
            v3 = round(v3, *cast(ulong*)(p + 16)); v4 = round(v4, *cast(ulong*)(p + 24));
            p += 32;
        } while (p <= limit);
        h = rotl(v1, 1) + rotl(v2, 7) + rotl(v3, 12) + rotl(v4, 18);
        h = merge(h, v1); h = merge(h, v2); h = merge(h, v3); h = merge(h, v4);
    }
    else h = seed + P5;
    h += d.length;
    for (; p + 8 <= end; p += 8) h = rotl(h ^ round(0, *cast(ulong*)p), 27) * P1 + P4;
    if (p + 4 <= end) { h = rotl(h ^ *cast(uint*)p * P1, 23) * P2 + P3; p += 4; }
    for (; p < end; p++) h = rotl(h ^ *p * P5, 11) * P1;
    h ^= h >> 33; h *= P2; h ^= h >> 29; h *= P3; h ^= h >> 32;
    return h;
}

__gshared ubyte[] data;
extern(C) void setup() { Rng r; data = array!ubyte(1 << 20); foreach (ref x; data) x = cast(ubyte)r.next(); }

extern(C) ulong kernel()
{
    ulong h = xxh64(data, 0);
    foreach (i; 0 .. 100_000) h = xxh64(data[i .. i + (i & 63)], h);
    return h;
}
