/* REQUIRED_ARGS: -O
 * A common subexpression of a register variable plus a constant is restored with an
 * LEA only when the constant fits its 32 bit displacement (std.datetime toTimeSpec)
 */

struct timespec { long tv_sec; long tv_nsec; }

long sec(long t) { return (t - 621_355_968_000_000_000L) / 10_000_000; }
long frac(long h) { return h - (h / 10_000_000) * 10_000_000; }
pragma(inline, false) timespec ts(long t) { return timespec(sec(t), frac(t - 621_355_968_000_000_000L) * 100); }

pragma(inline, false) void f(long a, long m, ref timespec[2] t)
{
    t[0] = ts(a);
    t[1] = ts(m);
}

void main()
{
    timespec[2] t;
    f(634_216_572_300_000_000L, 636_741_372_300_000_005L, t);
    assert(t[0].tv_sec == 1_286_060_430 && t[0].tv_nsec == 0);
    assert(t[1].tv_sec == 1_538_540_430 && t[1].tv_nsec == 500);
}
