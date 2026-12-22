/* REQUIRED_ARGS: -O
PERMUTE_ARGS: -inline -release -boundscheck=off
*/
// Bytes, shorts and 32 bit words that a loop stores and loads again are kept in registers: what is kept has to be
// what the load gives, with the upper bits clear

struct S { ubyte b; ushort s; uint u; ulong pad; }

ulong bytes(ref S x, int n, int k) { ulong t; foreach (i; 0 .. n) { t += x.b; x.b = cast(ubyte)(x.b * 7 + k); } return t; }
ulong shorts(ref S x, int n, int k) { ulong t; foreach (i; 0 .. n) { t += x.s; x.s = cast(ushort)(k - x.s); } return t; }
ulong words(ref S x, int n, long k) { ulong t; foreach (i; 0 .. n) { t += x.u; x.u = cast(uint)(k - i); } return t; }
int above(ref S x, int n, int k) { int t; foreach (i; 0 .. n) { if (x.b > 200) t++; x.b = cast(ubyte)(x.b - k); } return t; }
ulong nextByte(ubyte[] a, int n, int k) { ulong t; foreach (i; 0 .. n) { t += a[i]; a[i + 1] = cast(ubyte)(a[i] - k); } return t; }
ulong nextWord(uint[] a, int n, long k) { ulong t; foreach (i; 0 .. n) { t += a[i]; a[i + 1] = cast(uint)(k + i); } return t; }
long digits(int n, ulong v0, ubyte v2)
{
    for (int i = n; i < 16; i += 2)
        if (v2 % 10 >= cast(byte)0)
            v2 = cast(ubyte)(0 - (v2 != v0 ? v2 : 231));
    return v2 * 31;
}

ulong[7] all(int k)
{
    S x = S(5, 9, 4000000000);
    ubyte[20] a; a[0] = 3;
    uint[20] u; u[0] = 4000000001;
    ulong[7] r;
    r[0] = bytes(x, 9, k);
    r[1] = shorts(x, 9, k);
    r[2] = words(x, 9, k * 0x7_0000_0001L);
    r[3] = above(x, 9, k);
    r[4] = nextByte(a[], 15, k);
    r[5] = nextWord(u[], 15, k * 0x7_0000_0001L);
    r[6] = digits(k + 9, 17, 12);
    return r;
}

template expected(int k) { static immutable ulong[7] expected = all(k); }

void main()
{
    static foreach (k; -3 .. 4)
    {{
        const r = all(k);
        foreach (i, x; r) if (x != expected!k[i]) assert(0);        // (not dropped by -release)
    }}
}
