// REQUIRED_ARGS: -O
// Filling a local array while register variables hold the other index
// registers leaves one for the destination (an ICE on 32-bit x86).

immutable long[] counts = [1, 2, 3];

long[] values() { return [0, 1, 7, 0x8000_0000, uint.max]; }

void run()
{
    foreach (a; values())
        foreach (c; counts)
        {
            short[3] arr = cast(short) a;
            if (arr[2] != cast(short) a)
                assert(0);
        }
}

void main()
{
    run();
}
