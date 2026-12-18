// A compare that several selects choose by is made where each needs it, not
// kept as a 0 or 1 that each tests again.

struct Rec { uint key; float[17] pad; }

// lower bound: the compare picks both ends of the range
size_t ops16_lowerBound(const(Rec)[] a, uint key)
{
    size_t lo = 0, hi = a.length;
    while (lo < hi)
    {
        const mid = (lo + hi) / 2;
        const less = a.ptr[mid].key < key;
        lo = less ? mid + 1 : lo;
        hi = less ? hi : mid;
    }
    return lo;
}

// a store between the compare and its second use: the compare reads registers only
int ops8_storeBetween(int a, int b, int* p, int* q)
{
    const c = a < b;
    *p = c ? a : b;
    *q = 1;
    return c ? b : a;
}

int no0_cset_twoSels(int a, int b, int x, int y)
{
    const c = a < b;
    return (c ? x : y) + (c ? y : x);
}

void main()
{
    Rec[10] r;
    foreach (i, ref x; r)
        x.key = cast(uint)(i * 3);
    assert(ops16_lowerBound(r[], 0) == 0);
    assert(ops16_lowerBound(r[], 1) == 1);
    assert(ops16_lowerBound(r[], 3) == 1);
    assert(ops16_lowerBound(r[], 27) == 9);
    assert(ops16_lowerBound(r[], 28) == 10);
    assert(ops16_lowerBound(r[0 .. 0], 5) == 0);
    int p, q;
    assert(ops8_storeBetween(1, 2, &p, &q) == 2 && p == 1 && q == 1);
    assert(ops8_storeBetween(5, 2, &p, &q) == 5 && p == 2);
    assert(no0_cset_twoSels(1, 2, 10, 20) == 30);
}
