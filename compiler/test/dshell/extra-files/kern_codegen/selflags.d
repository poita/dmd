// Selects by different conditions of one comparison of the same values are made
// with the flags of one compare instruction.

pragma(inline, true) double floorSmall(double v)
{
    const t = cast(double) cast(long) v;
    if (t == v)
        return v;
    return t > v ? t - 1.0 : t;
}

double no1_fcmp_floorQuarter(double x) { return floorSmall(x * 0.25); }

long no1_cmp_clampOrder(long a, long b)
{
    const lo = a < b ? a : b;
    const sign = a == b ? 0 : 1;
    return lo + sign;
}

void main()
{
    assert(no1_fcmp_floorQuarter(9.0) == 2.0);
    assert(no1_fcmp_floorQuarter(-1.0) == -1.0);
    assert(no1_fcmp_floorQuarter(8.0) == 2.0);
    assert(no1_cmp_clampOrder(3, 5) == 4);
    assert(no1_cmp_clampOrder(5, 5) == 5);
    assert(no1_cmp_clampOrder(7, 2) == 3);
}
