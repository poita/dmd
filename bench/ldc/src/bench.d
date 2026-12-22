/// Harness shared by the benchmarks: runs `kernel()` a few times, prints its result and the best time in ns.
/// Each benchmark defines `extern(C) void setup()` and `extern(C) ulong kernel()`. Everything is -betterC, so
/// that the arm64 build needs no druntime.
module bench;

import core.stdc.stdio;
import core.stdc.stdlib;
import core.sys.posix.time;

nothrow @nogc:

extern(C) void setup();
extern(C) ulong kernel();

/// Small deterministic generator for inputs
struct Rng
{
nothrow @nogc:
    ulong s = 0x9E3779B97F4A7C15;
    ulong next() { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
    uint below(uint n) { return cast(uint)((next() >> 32) * n >> 32); }
    double unit() { return (next() >> 11) * (1.0 / (1UL << 53)); }
}

T[] array(T)(size_t n) @trusted
{
    auto p = cast(T*)calloc(n, T.sizeof);
    return p[0 .. n];
}

ulong bits(double d) @trusted { return *cast(ulong*)&d; }
ulong bits(float d) @trusted { return *cast(uint*)&d; }

private long now()
{
    timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1_000_000_000L + t.tv_nsec;
}

extern(C) int main(int argc, char** argv)
{
    const minMs = argc > 1 ? atoi(argv[1]) : 0;     // keep repeating for this long; 0: run once
    setup();
    long best = long.max, total;
    ulong r;
    do
    {
        const t0 = now();
        r = kernel();
        const t = now() - t0;
        if (t < best) best = t;
        total += t;
    } while (total < minMs * 1_000_000L);
    printf("%016llx %lld\n", r, best);
    return 0;
}
