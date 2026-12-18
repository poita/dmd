// A floating point constant that fmov cannot make is one load from the
// function's literal pool, not built in an integer register and moved over.

double ops4_poly(double x)
{
    return x * 1.2345 + 6.789;
}

float ops4_polyf(float x)
{
    return x * 1.2345f + 6.789f;
}

// the same constant twice, in a float and in a double
double ops6_mixed(float x, double y)
{
    return (x * 0.1f) + y * 0.1;
}

double pick(int k, double x)
{
    switch (k)
    {
        case 0: return x * 1.1;
        case 1: return x * 2.2 + 3.3;
        case 2: return x - 4.4;
        default: return 5.5;
    }
}

void main()
{
    assert(ops4_poly(2.0) == 2.0 * 1.2345 + 6.789);
    assert(ops4_polyf(2.0f) == 2.0f * 1.2345f + 6.789f);
    float f = 3.0f;
    double d = 4.0;
    assert(ops6_mixed(f, d) == cast(double)(f * 0.1f) + d * 0.1);
    assert(pick(0, 2.0) == 2.0 * 1.1);
    assert(pick(1, 2.0) == 2.0 * 2.2 + 3.3);
    assert(pick(2, 2.0) == 2.0 - 4.4);
    assert(pick(7, 2.0) == 5.5);
}
