// Reading a float's bits as an integer, or an integer's as a float, moves
// them between registers instead of through the stack.

bool nonFinite(float x) @trusted { return (*cast(const(uint)*)&x & 0x7f80_0000) == 0x7f80_0000; }
bool signBit(double x) @trusted { return (*cast(const(ulong)*)&x >> 63) != 0; }
double pow2(int k) @trusted { const ulong bits = cast(ulong)(k + 1023) << 52; return *cast(const(double)*)&bits; }
float fromBits(uint u) @trusted { return *cast(const(float)*)&u; }

bool no0_str_nonFinite(float x) { return nonFinite(x); }
bool no0_str_signBit(double x) { return signBit(x); }
double no0_str_pow2(int k) { return pow2(k); }
float no0_str_fromBits(uint u) { return fromBits(u); }

float no0_str_clean(float x)
{
    if (nonFinite(x)) return 0;
    return x * 2;
}

void main()
{
    assert(no0_str_nonFinite(float.infinity));
    assert(no0_str_nonFinite(-float.nan));
    assert(!no0_str_nonFinite(1.5f));
    assert(no0_str_signBit(-0.0));
    assert(!no0_str_signBit(2.0));
    assert(no0_str_pow2(3) == 8.0);
    assert(no0_str_pow2(-2) == 0.25);
    assert(no0_str_fromBits(0x3fc0_0000) == 1.5f);
    assert(no0_str_clean(float.infinity) == 0);
    assert(no0_str_clean(1.5f) == 3.0f);
}
