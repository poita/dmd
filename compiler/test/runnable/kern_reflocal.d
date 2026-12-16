/* REQUIRED_ARGS: -O -release -inline
 * Direct lowering: ref locals (foreach ref), null slices, `is` on slices, slice to pointer casts.
 */
int f(int[] a) { int s; foreach (ref x; a) { x += 1; s += x; } ref int y = a[0]; y = 5; return s; }
struct P { int a; double b; }
double g(P[] ps) { double t = 0; foreach (ref p; ps) { p.a *= 2; t += p.b * p.a; } return t; }
int h(int k) { int loc = k; ref int r = loc; r += 3; return loc; }
int[] pick(int[] a, bool b) { if (b) return null; return a; }
size_t len(int[] a) { int[] z = null; if (a.length > 2) z = a; return z.length + (z is null ? 100 : 0) + (z !is a ? 1000 : 0); }
int sum(int[] a) { int* p = cast(int*) a; int s; foreach (i; 0 .. a.length) s += p[i]; return s; }

void main()
{
    int[3] a = [1, 2, 3];
    assert(f(a[]) == 9); assert(a[0] == 5 && a[1] == 3 && a[2] == 4);
    P[2] ps = [P(1, 0.5), P(2, 1.5)];
    assert(g(ps[]) == 0.5 * 2 + 1.5 * 4); assert(ps[1].a == 4);
    assert(h(4) == 7);
    int[3] x = [1, 2, 3];
    assert(pick(x[], true).length == 0 && pick(x[], true).ptr is null && pick(x[], false).length == 3);
    assert(len(x[]) == 3); assert(len(x[0 .. 1]) == 1100);
    assert(sum(x[]) == 6);
}
