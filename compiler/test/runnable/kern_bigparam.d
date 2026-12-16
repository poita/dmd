/* REQUIRED_ARGS: -O -release -inline
 * Direct lowering: AArch64 passes a struct over 16 bytes (not an HFA) as the address of a
 * caller's copy; the callee reads and writes the fields through it (no-op test elsewhere).
 */
struct C { int a; float b; long c; int d; ubyte e; }

pragma(inline, false) bool better(const C other, uint k, const ref C mine)
{
    return other.a + k > mine.a && other.c > mine.c && other.e == 3;
}

pragma(inline, false) int change(C x)
{
    x.a += 5;
    x.c *= 2;
    return x.a + cast(int) x.c + x.e;
}

int main()
{
    C m = C(1, 2.0f, 10, 4, 0);
    C o = C(1, 0.5f, 11, 7, 3);
    if (!better(o, 2, m)) assert(0);
    o.e = 4;
    if (better(o, 2, m)) assert(0);
    if (change(o) != 6 + 22 + 4) assert(0);
    if (o.a != 1 || o.c != 11) assert(0);
    return 0;
}
