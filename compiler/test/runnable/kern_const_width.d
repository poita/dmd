/* REQUIRED_ARGS: -O -inline
PERMUTE_ARGS: -release -boundscheck=off
*/
// A product of 32 bits that turns out to be constant after the zero-extension of it has been dropped:
// it is an operand of 64 bits then, with its upper half clear

void store(long[] a, uint v2, uint v3) { a[v3 & 15] = v2 * 31; }
long sum(int[] a, int v1, uint v2, uint v3) { a[v3 & 15] = v1; return v1 + v2 * 31; }
long product(int[] a, int v1, uint v2, uint v3) { a[v3 & 15] = v1; return (v1 + 0L) * (v2 * 31); }
int less(int[] a, long x, uint v2, uint v3) { a[v3 & 15] = 1; return x < v2 * 31; }

long mixed(int[] a, long[] b, short v0, int v1, uint v2)
{
    long g = 0;
    short v4 = cast(short)219;
    a[v2 & 15] = 1;
    v4 = cast(short)(cast(ulong)(v4 - v2) + b[13]);
    a[v4 & 15] = cast(int)v2;
    return g * 31 + v0 * 31 + v1 * 31 + v2 * 31 + v4 * 31;
}

pragma(inline, false) void check(long x, long y) { if (x != y) assert(0); }     // (not dropped by -release)

void main()
{
    int[16] a;
    long[16] b;
    foreach (s; 0 .. 2)
    {
        store(b[], cast(uint)(s * 0 - 2), s);
        check(b[s], 4294967234);
        check(sum(a[], s, cast(uint)(s * 0 - 2), s), 4294967234 + s);
        check(product(a[], s + 1, cast(uint)(s * 0 - 2), s), 4294967234 * (s + 1));
        check(less(a[], s, cast(uint)(s * 0 - 2), s), 1);
        check(mixed(a[], b[], cast(short)(s * 4 + 15), s * -2 + 6, cast(uint)(s * 0 - 2)), 4294974736 + s * 62);
    }
}
