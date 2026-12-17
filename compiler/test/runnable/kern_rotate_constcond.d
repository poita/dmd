// REQUIRED_ARGS: -O
// Loops whose condition the optimizer folds to false leave their body and
// increment as a cycle of blocks nothing reaches (loops lowered with the test
// at the bottom)

int f(int n)
{
    int s = n;
    for (uint i = 0; i < 0u; i++)
    {
        s += i;
        n = s * 2;
    }
    return s + n;
}

int g(int[] a)
{
    int s;
    for (size_t i = 0; i < a.length && false; i++)
        s += a[i];
    for (size_t i = 0; i < a.length; i++)
        s += a[i];
    return s;
}

void main()
{
    assert(f(3) == 6);
    assert(g([1, 2, 3]) == 6);
}
