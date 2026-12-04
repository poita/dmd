// PERMUTE_ARGS: -O -inline -release

// A struct of two integers copied whole into another struct

import core.atomic;

struct Pair { size_t a, b; }  // as large as a double-width CAS

pragma(inline, true) size_t[2] bits(Pair value)
{
    const size_t[2] desired = *cast(size_t[2]*) &value;
    return desired;
}

pragma(inline, false) Pair copyOf(Pair v)
{
    Pair w = void;
    w = v;
    return w;
}

void main()
{
    shared Pair p = Pair(1, 2);
    assert(cas(&p, Pair(1, 2), Pair(3, 4)));
    assert(atomicLoad(p) == Pair(3, 4));
    assert(!cas(&p, Pair(1, 2), Pair(5, 6)));

    const r = bits(Pair(7, 8));
    assert(r[0] == 7 && r[1] == 8);
    assert(copyOf(Pair(9, 10)) == Pair(9, 10));
}
