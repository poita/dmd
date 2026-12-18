// A compare of narrow values whose upper bits are known clear needs no extension
// of them, and a test of a value that is 0 or 1 against 1 is a test for not 0.

struct R { size_t[] at; size_t i, n; bool listed; }

bool done(ref const R r) { return r.listed ? r.at.length == 0 : r.i >= r.n; }

size_t no0_uxtb_steps(ref R r)
{
    size_t k;
    while (!done(r))
    {
        if (r.listed) r.at = r.at[1 .. $]; else r.i++;
        k++;
    }
    return k;
}

int no0_uxtb_byteOrder(const(ubyte)[] s, size_t i) { return s[i] < s[i + 1] ? 1 : 2; }

void main()
{
    size_t[3] a = [1, 2, 3];
    R r = R(a[], 0, 0, true);
    assert(no0_uxtb_steps(r) == 3);
    R q = R(null, 2, 7, false);
    assert(no0_uxtb_steps(q) == 5);
    const ubyte[3] s = [200, 7, 9];
    assert(no0_uxtb_byteOrder(s[], 0) == 2);
    assert(no0_uxtb_byteOrder(s[], 1) == 1);
}
