// REQUIRED_ARGS: -O
// PERMUTE_ARGS: -inline
// `(p = 0) && f()` with a void `f()` folds to its left operand: the
// assignment of the null an inlined call returns must stay

__gshared long calls;

pragma(inline, false) void count(size_t n) nothrow @nogc
{
    calls += n + 1;
}

void* inner(size_t n) nothrow @nogc
{
    if (n == 0)
        return null;
    return cast(void*) 0x1000;
}

void* outer(size_t n) nothrow @nogc
{
    auto p = inner(n);
    if (p !is null)
        count(n);
    return p;
}

void main()
{
    assert(outer(0) is null);
    assert(calls == 0);
    assert(outer(3) == cast(void*) 0x1000);
    assert(calls == 4);
}
