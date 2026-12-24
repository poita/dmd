// REQUIRED_ARGS: -O
// Two running totals that are added to each other are not two reductions (DMD_KERN=1, DMD_NEWCG=1)

pragma(inline, false) int each(size_t n, int a, int b)
{
    foreach (i; 0 .. n) { b += a; a = b; }
    return a * 3 + b;
}

pragma(inline, false) ulong bits(size_t n, ulong a, ulong b)
{
    foreach (i; 0 .. n) { b ^= a; a = b; }
    return a * 3 + b;
}

// these two are
pragma(inline, false) int apart(const(int)[] x, int a, int b)
{
    foreach (v; x) { a += v; b ^= v; }
    return a * 3 + b;
}

pragma(inline, false) int add(int a, int b) { return a + b; }
pragma(inline, false) ulong xor(ulong a, ulong b) { return a ^ b; }

void main()
{
    int[40] x;
    foreach (i, ref v; x) v = cast(int)(i * 7 + 1);
    foreach (n; 0 .. 40)
    {
        int a = 7, b = 2, c = 5, d = 9;
        ulong p = 0x1234, q = 0xFF00FF;
        foreach (i; 0 .. n)
        {
            b = add(b, a); a = b;
            q = xor(q, p); p = q;
            c = add(c, x[i]); d = cast(int)xor(d, x[i]);
        }
        assert(each(n, 7, 2) == a * 3 + b);
        assert(bits(n, 0x1234, 0xFF00FF) == p * 3 + q);
        assert(apart(x[0 .. n], 5, 9) == c * 3 + d);
    }
}
