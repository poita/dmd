// REQUIRED_ARGS: -O
// A struct of an int and a float, split into one integer pair of constants,
// holds the float's bits (32-bit Windows had the float 3.0f as the integer 3).

import std.typecons : tuple;

void main()
{
    auto t = tuple(1.0) ~ tuple(42, 3.0f);
    assert(t[0] == 1.0);
    assert(t[1] == 42);
    assert(t[2] == 3.0f);
}
