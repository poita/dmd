// PERMUTE_ARGS: -O -release -inline -g
// Loop variables that live in frame slots and are shifted into each other on the back edge,
// and an induction variable whose start is a value read back from the frame.
import core.stdc.stdio;

struct Gen
{
    uint[6] s = [123456789, 362436069, 521288629, 88675123, 5783321, 6615241];
    uint value = 7;
    void pop()
    {
        auto x = s[0] ^ (s[0] >> 2);
        s[0] = s[1]; s[1] = s[2]; s[2] = s[3]; s[3] = s[4];
        s[4] = s[4] ^ (s[4] << 4) ^ x ^ (x << 1);
        value = s[4] + (s[5] += 362_437);
    }
}

pragma(inline, false) void sink(ulong v, ref ulong sum) { sum = sum * 31 + v; }

pragma(inline, false) ulong viaCalls()
{
    Gen g;
    ulong sum;
    foreach (k; 0 .. 5) { sink(g.value, sum); g.pop(); }
    return sum;
}

pragma(inline, false) ulong reference()
{
    Gen g;
    ulong sum;
    foreach (k; 0 .. 5) { sum = sum * 31 + g.value; g.pop(); }
    return sum;
}

__gshared int count;
struct E { long a, b; }
pragma(inline, false) void touch(ref E e) { count += cast(int)e.a; }
pragma(inline, false) void backwards(scope E[] a)
{
    foreach_reverse (ref E e; a)
        touch(e);
}

void main()
{
    const r = reference();
    assert(viaCalls() == r);
    E[3] es = [E(1, 0), E(10, 0), E(100, 0)];
    backwards(es[]);
    assert(count == 111);
}
