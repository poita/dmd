import lib;

pragma(inline, false) extern(C) int runDepTests()
{
    return runTests();
}
