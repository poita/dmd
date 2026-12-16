/* REQUIRED_ARGS: -O -release -inline
 * A local whose address is passed (out/ref) in a switch condition or a case body
 * must stay in memory (direct lowering scanned no switch statements).
 */
int rq(float x, out double r) { r = x * 2.0; return cast(int) x & 3; }
void bump(ref double d) { d += 1; }

float scos(float x)
{
    double r;
    switch (rq(x, r))
    {
        case 0: return cast(float)(1 - r*r);
        case 1: return cast(float)(-r);
        case 2: return cast(float)(r*r - 1);
        default: return cast(float) r;
    }
}

double inCase(int k)
{
    double d = 1;
    switch (k)
    {
        case 1: bump(d); break;
        default: bump(d); bump(d); break;
    }
    return d;
}

void main()
{
    assert(scos(1) == -2);
    assert(scos(2) == 15);
    assert(scos(3) == 6);
    assert(scos(4) == -63);
    assert(inCase(1) == 2);
    assert(inCase(5) == 3);
}
