// PERMUTE_ARGS: -O
// AArch64 trapped in aggregateAddress on `?:` between aggregate rvalues
// (static array literals, struct literals) without -O

int[2] f(bool c, int a)
{
    return c ? [a, a] : [a, a];
}

struct Size { ushort width, height; }

ushort[2] g(Size* s)
{
    return s is null ? [ushort(0), ushort(0)] : [s.width, s.height];
}

float[2] hfa(bool c, float x)
{
    return c ? [x, 2 * x] : [3 * x, 4 * x];
}

int[8] big(bool c, int a)
{
    return c ? [a, a, a, a, a, a, a, a] : [1, 2, 3, 4, 5, 6, 7, a];
}

int[3] nested(int k, int a)
{
    return k == 0 ? [a, 0, 0] : k == 1 ? [0, a, 0] : [0, 0, a];
}

struct S { int x, y, z; }

S st(bool c, int a)
{
    return c ? S(a, 1, 2) : S(3, a, 4);
}

int sum(int[4] v) { return v[0] + v[1] + v[2] + v[3]; }

int arg(bool c, int a)
{
    return sum(c ? [a, a, a, a] : [1, 2, 3, a]);
}

int local(bool c, int a)
{
    int[2] v = c ? [a, 1] : [2, a];
    return v[0] * 10 + v[1];
}

// small aggregates returned in registers
int[2] two(int a) { return [a, a + 1]; }
float[2] twof(float a) { return [a, a + 1]; }
int[2] calls(bool c, int a) { return c ? two(a) : two(a * 10); }
float[2] callsf(bool c, float a) { return c ? twof(a) : [a, a]; }
S calls3(bool c, int a) { return c ? st(true, a) : st(false, a); }

int main()
{
    assert(f(true, 5) == [5, 5]);
    assert(f(false, 6) == [6, 6]);
    Size sz = Size(3, 4);
    assert(g(null) == [0, 0]);
    assert(g(&sz) == [3, 4]);
    assert(hfa(true, 1) == [1, 2]);
    assert(hfa(false, 1) == [3, 4]);
    assert(big(true, 9) == [9, 9, 9, 9, 9, 9, 9, 9]);
    assert(big(false, 9) == [1, 2, 3, 4, 5, 6, 7, 9]);
    assert(nested(0, 7) == [7, 0, 0]);
    assert(nested(1, 7) == [0, 7, 0]);
    assert(nested(2, 7) == [0, 0, 7]);
    assert(st(true, 8) == S(8, 1, 2));
    assert(st(false, 8) == S(3, 8, 4));
    assert(arg(true, 2) == 8);
    assert(arg(false, 2) == 8);
    assert(local(true, 5) == 51);
    assert(local(false, 5) == 25);
    assert(calls(true, 2) == [2, 3]);
    assert(calls(false, 2) == [20, 21]);
    assert(callsf(true, 2) == [2, 3]);
    assert(callsf(false, 2) == [2, 2]);
    assert(calls3(true, 8) == S(8, 1, 2));
    assert(calls3(false, 8) == S(3, 8, 4));
    return 0;
}
