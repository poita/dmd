/* REQUIRED_ARGS: -O -release -inline
 * Direct lowering of nested functions: the context is a hidden parameter; locals of
 * enclosing functions are reached through it (at their frame offsets, or in a closure),
 * nested functions are called with the context getEthis() makes, and an enclosing
 * function's result variable (NRVO) is left to the elem path.
 */
int[] g = [5, 3, 8, 1, 9, 2, 7];

int apply(alias f)(int[] a) { int s; foreach (x; a) s += f(x); return s; }

int f1(int m) { return apply!(x => x > m ? x * m : 0)(g); }

int f2(int m)
{
    int acc = 0;
    void add(int x) { acc += x * m; }
    foreach (x; g) add(x);
    return acc;
}

int f3(int m)
{
    int base = m * 2;
    int inner(int x)
    {
        int deeper(int y) { return y + base + m; }
        return deeper(x) * 2;
    }
    return inner(3);
}

struct S { int v; int addAll(int[] a) { return apply!(x => x + v)(a); } }

int delegate(int) makeAdder(int k) { return (int x) => x + k; }   // a closure

struct T32 { int opApply(int delegate(ref int) dg) { int x = 1; return dg(x); } }
struct S32
{
    int a, v, x, y, z;
    static S32 make(int v)
    {
        S32 result;
        T32 t;
        result.v = v;
        foreach (i; t) { result.v += 1; break; }
        return result;
    }
}

void main()
{
    static immutable int[4] w1 = [0, 35, 64, 87], w2 = [0, 35, 70, 105], w3 = [6, 12, 18, 24];
    foreach (m; 0 .. 4)
    {
        assert(f1(m) == w1[m]);
        assert(f2(m) == w2[m]);
        assert(f3(m) == w3[m]);
        assert(S(m).addAll(g) == 35 + 7 * m);
        assert(makeAdder(m)(10) == 10 + m);
    }
    assert(S32.make(5).v == 6);
}
