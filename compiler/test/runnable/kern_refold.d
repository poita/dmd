// Operations whose operands become constants after a loop is unrolled or a call is inlined
// REQUIRED_ARGS: -O -inline

pragma(inline, false) ulong opaque(ulong x) { return x; }

ulong rotl(ulong x, uint r) { return x << r | x >> (64 - r); }
uint rotr32(uint x, uint r) { return x >> r | x << (32 - r); }

ulong rd(const(ubyte)[] d, size_t o)
{
    ulong v;
    foreach (k; 0 .. 8)
        v |= cast(ulong) d[o + k] << (8 * k);
    return v;
}

ulong mix(ulong a)
{
    ulong h = 0;
    foreach (k; 0 .. 4)
    {
        h += rotl(a, k * 7 + 1) ^ (a >> (k * 13)) ^ (cast(long) a >> k);
        h *= k | 1;
        h -= rotr32(cast(uint) a, k + 3) & (0xFFu << (k * 8));
    }
    return h;
}

ulong mixRef(ulong a)
{
    ulong h = 0;
    for (uint k = cast(uint) opaque(0); k < opaque(4); k++)
    {
        h += rotl(a, k * 7 + 1) ^ (a >> (k * 13)) ^ (cast(long) a >> k);
        h *= k | 1;
        h -= rotr32(cast(uint) a, k + 3) & (0xFFu << (k * 8));
    }
    return h;
}

void main()
{
    ubyte[16] b = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    assert(rd(b[], 0) == 0x0807060504030201UL);
    assert(rd(b[], 8) == 0x100F0E0D0C0B0A09UL);
    assert(rotl(3, 1) + 3 == 9);
    assert(rotl(0x8000000000000001UL, 4) == 0x18);
    assert(rotr32(0x80000001u, 4) == 0x18000000u);
    foreach (a; [0UL, 1UL, 0x27D4EB2F165667C5UL, ulong.max, 0x8000000000000000UL])
    {
        assert(mix(a) == mixRef(a));
        assert(mix(opaque(a)) == mixRef(a));
    }
}
