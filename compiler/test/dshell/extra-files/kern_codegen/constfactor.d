// A constant factor that a multiply takes in a register is made before the
// loop, not each time round.

struct Rec { uint key; float[17] pad; }

uint loop6_sumKeys(const(Rec)* a, size_t n, size_t step)
{
    uint s;
    for (size_t i = 0; i < n; i += step)
        s += a[i].key;
    return s;
}

void main()
{
    Rec[10] r;
    foreach (i, ref x; r)
        x.key = cast(uint) i;
    assert(loop6_sumKeys(r.ptr, 10, 3) == 0 + 3 + 6 + 9);
    assert(loop6_sumKeys(r.ptr, 0, 1) == 0);
}
