// A floor made of a truncation and two tests, whose arms are a few cheap floating
// point operations, is made of selects instead of a branch that cannot be predicted.

pragma(inline, true) double floorSmall(double v)
{
    const t = cast(double) cast(long) v;
    if (t == v)
        return v;
    return t > v ? t - 1.0 : t;
}

double no0_bcc_scaledFloor(double x) { return floorSmall(x * 0.25) * 4.0; }

int no0_bcc_quadrant(double k) { return cast(int)(k - 4.0 * floorSmall(k * 0.25)); }

void main()
{
    assert(no0_bcc_scaledFloor(9.0) == 8.0);
    assert(no0_bcc_scaledFloor(8.0) == 8.0);
    assert(no0_bcc_scaledFloor(-1.0) == -4.0);
    assert(no0_bcc_scaledFloor(-0.0) is -0.0);
    assert(no0_bcc_quadrant(7.0) == 3);
    assert(no0_bcc_quadrant(-1.0) == 3);
    assert(no0_bcc_quadrant(8.0) == 0);
}
