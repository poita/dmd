// Little-endian values put together from consecutive bytes are one load.

ulong ops1_readU64(const(ubyte)* p)
{
    ulong v;
    foreach (i; 0 .. 8)
        v |= cast(ulong) p[i] << (8 * i);
    return v;
}

uint ops1_readU32(const(ubyte)* p)
{
    uint v;
    foreach (i; 0 .. 4)
        v |= cast(uint) p[i] << (8 * i);
    return v;
}

uint ops1_readU16(const(ubyte)* p)
{
    return p[3] | (p[4] << 8);
}

ulong ops1_halves(const(ushort)* p)
{
    return p[0] | (cast(ulong) p[1] << 16) | (cast(ulong) p[2] << 32) | (cast(ulong) p[3] << 48);
}

// a store between the byte loads may write one of them
ulong storeBetween(ubyte* p, ubyte x)
{
    ulong v = p[0];
    p[1] = x;
    foreach (i; 1 .. 8)
        v |= cast(ulong) p[i] << (8 * i);
    return v;
}

// not consecutive: byte 2 is missing, byte 3 is put twice
ulong gap(const(ubyte)* p)
{
    return p[0] | (p[1] << 8) | (cast(ulong) p[3] << 24) | (cast(ulong) p[3] << 32);
}

// a partial value is used as well
ulong partial(const(ubyte)* p, out uint lo)
{
    const a = p[0] | (p[1] << 8);
    lo = a;
    return a | (p[2] << 16) | (cast(ulong) p[3] << 24);
}

void main()
{
    ubyte[16] b;
    foreach (i, ref x; b)
        x = cast(ubyte)(0x11 * (i + 1));
    assert(ops1_readU64(b.ptr) == 0x8877665544332211);
    assert(ops1_readU64(b.ptr + 3) == 0xBBAA998877665544);
    assert(ops1_readU32(b.ptr + 1) == 0x55443322);
    assert(ops1_readU16(b.ptr) == 0x5544);
    ushort[4] h = [0x1234, 0x5678, 0x9ABC, 0xDEF0];
    assert(ops1_halves(h.ptr) == 0xDEF09ABC56781234);
    ubyte[16] c = b;
    assert(storeBetween(c.ptr, 0x77) == 0x8877665544337711 && c[1] == 0x77);
    assert(gap(b.ptr) == 0x44_4400_2211);
    uint lo;
    assert(partial(b.ptr, lo) == 0x44332211 && lo == 0x2211);
}
