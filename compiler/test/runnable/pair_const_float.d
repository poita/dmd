// REQUIRED_ARGS: -O
// A struct of an int and a float, split into one integer pair of constants,
// holds the float's bits (32-bit Windows had the float 3.0f as the integer 3,
// and with the float first, folded the pair as a complex number).

import std.typecons : Tuple, tuple;

void main()
{
    auto t = tuple(1.0) ~ tuple(42, 3.0f);
    assert(t[0] == 1.0);
    assert(t[1] == 42);
    assert(t[2] == 3.0f);

    alias T = Tuple!(float, int);
    T[2] vals = [ T(2.0f, 1), T(0.5f, -1) ];
    assert(vals[0][0] == 2.0f && vals[0][1] == 1);
    assert(vals[1][0] == 0.5f && vals[1][1] == -1);

    alias D = Tuple!(double, long);
    D[1] dvals = [ D(2.5, 7) ];
    assert(dvals[0][0] == 2.5 && dvals[0][1] == 7);
}
