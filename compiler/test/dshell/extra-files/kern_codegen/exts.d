// Values whose upper bits are clear in their register already are not extended again.

struct Teams
{
    ubyte[16] teams;
    ubyte teamOf(ubyte p) const { return p < teams.length ? teams[p] : p; }
    bool allied(ubyte a, ubyte b) const { return teamOf(a) == teamOf(b); }
}

bool ops11_allied(ref const Teams t, ubyte a, ubyte b)
{
    return t.allied(a, b);
}

int loop18_countAllied(ref const Teams t, ubyte owner, uint n)
{
    int c;
    foreach (ubyte p; 0 .. cast(ubyte) n)
        if (t.allied(p, owner))
            c++;
    return c;
}

uint ops5_pick(const(ubyte)* p, size_t i, bool c)
{
    ubyte v = c ? p[i] : p[i + 7];
    return v;
}

// the sign bit of the byte is clear after the shift
int ops2_halfByte(const(ubyte)* p)
{
    byte x = cast(byte)(p[0] >> 1);
    return x;
}

// sign bits are set: the extension stays
int signedByte(const(ubyte)* p)
{
    byte x = cast(byte)(p[0] + 1);
    return x;
}

// garbage above the narrow type is cleared before the shift
uint shiftedSum(ubyte a, ubyte b)
{
    ubyte s = cast(ubyte)(a + b);
    return cast(ubyte)(s >> 1);
}

void main()
{
    Teams t;
    foreach (i, ref x; t.teams)
        x = cast(ubyte)(i & 1);
    assert(ops11_allied(t, 2, 4));
    assert(!ops11_allied(t, 2, 5));
    assert(ops11_allied(t, 20, 20));
    assert(!ops11_allied(t, 20, 21));
    assert(loop18_countAllied(t, 3, 16) == 8);
    assert(loop18_countAllied(t, 3, 300) == 8);     // 300 as a ubyte is 44: players 16 .. 43 are their own teams
    ubyte[16] b;
    foreach (i, ref x; b)
        x = cast(ubyte)(0xF0 + i);
    assert(ops5_pick(b.ptr, 2, true) == 0xF2);
    assert(ops5_pick(b.ptr, 2, false) == 0xF9);
    assert(ops2_halfByte(b.ptr) == 0x78);
    assert(signedByte(b.ptr) == -15);
    assert(shiftedSum(200, 100) == 22);
}
