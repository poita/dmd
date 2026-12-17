/* REQUIRED_ARGS: -O -release -inline
 * Direct lowering: throw statements, foreach over a sequence (break and continue per copy
 * of the body) and parameters of nested struct type, which are not POD: passed as the
 * address of a copy.
 */
class MyEx : Exception { this(string m) { super(m); } }
__gshared MyEx gex;

int thrower(int x)
{
    if (x > 5) throw gex;
    return x * 2;
}

alias Seq(T...) = T;

int sq(int k)
{
    int s;
    foreach (i, T; Seq!(int, long, short, byte))
    {
        if (i == k) break;
        if (i == 1 && k == 3) continue;
        s = s + cast(int) T.sizeof;
    }
    return s;
}

int sumAll(R)(R r)
{
    int s;
    foreach (x; r.a) if (r.keep(x)) s += x;
    return s;
}

auto evens(int[] a, int m)
{
    struct R
    {
        int[] a;
        bool keep(int x) { return x % m == 0; }
    }
    return R(a);
}

int useSink(S)(S s, int k) { return s.get() + k; }
int passOn(S)(S s) { return useSink(s, 1); }

int nestedPass(int m)
{
    struct Big { int[] a; long b; int get() { return cast(int)(a.length + b) + m; } }
    struct Small { int a; int get() { return a + m; } }
    return passOn(Big([1, 2, 3], 4)) + passOn(Small(5));
}

void main()
{
    assert(nestedPass(10) == 34);
    gex = new MyEx("big");
    int caught, sum;
    foreach (x; 0 .. 10)
    {
        try sum += thrower(x);
        catch (MyEx e) caught++;
    }
    assert(caught == 4 && sum == 30);
    static immutable int[7] want = [0, 4, 12, 6, 15, 15, 15];
    foreach (k; 0 .. 7) assert(sq(k) == want[k]);
    assert(sumAll(evens([1, 2, 3, 4, 5, 6, 7, 8], 2)) == 20);
    assert(sumAll(evens([1, 2, 3, 4, 5, 6, 7, 8], 3)) == 9);
}
