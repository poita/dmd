// core.bitop.bt tests one bit of a bit array.

import core.bitop : bt;

bool test(const(size_t)* p, size_t i) { return bt(p, i) != 0; }

enum N = size_t.sizeof * 8;   // bits per element

void main()
{
    size_t[3] a = [0b1001, 0, cast(size_t) 1 << (N - 1)];
    assert(test(a.ptr, 0));
    assert(!test(a.ptr, 1));
    assert(test(a.ptr, 3));
    assert(!test(a.ptr, N));
    assert(test(a.ptr, 3 * N - 1));
    assert(!test(a.ptr, 3 * N - 2));
    foreach (i; 0 .. 3 * N)
        assert(test(a.ptr, i) == (i == 0 || i == 3 || i == 3 * N - 1));
    assert(bt(a.ptr, 3));
    if (bt(a.ptr, 2))
        assert(0);
}
