// An element-wise loop the new AArch64 code generator versions (its loads of
// t hoisted, its bounds checks removed, g.length unswitched) and vectorizes,
// with the clamps, the separate multiply and add (no FMA) and the stride-2
// stores kept exact. Prints a hash of every output, bounds failure included,
// over random, edge, clamp and special (NaN, inf, -0, subnormal) inputs and
// overlapping layouts, which must be the same for every build of it; with
// "bench", the microseconds per call over 256x256 texels instead.
module packdetail;

struct Tile { short[] r; ubyte[] g; float gain = 1, toMetres = 1 / 16383.0f; }
enum n = 256 * 256;

ubyte snorm8(float v) @safe pure nothrow @nogc
{
    int q = cast(int)(v * 127 + (v >= 0 ? 0.5f : -0.5f));
    q = q > 127 ? 127 : (q < -127 ? -127 : q);
    return cast(ubyte) cast(byte) q;
}

void verPackDetail(const(Tile)* t, ubyte[] dst) @safe pure nothrow @nogc
in (dst.length == n * 2)
{
    foreach (i; 0 .. n)
    {
        dst[i * 2]     = snorm8(t.r[i] * t.toMetres);
        dst[i * 2 + 1] = snorm8(t.g.length ? t.g[i] * (t.gain / 127) : 0);
    }
}

ulong rs = 88172645463325252UL;
ulong rnd() { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
float fbits(uint b) @trusted { return *cast(float*) &b; }

ulong hash = 14695981039346656037UL;
void mix(const(ubyte)[] b) { foreach (x; b) { hash ^= x; hash *= 1099511628211UL; } }
void mix(ulong v) { mix((cast(ubyte*) &v)[0 .. 8]); }
size_t cases;

// One call in a buffer laid out as [r | g | dst] (or overlapping, by layout),
// hashing all of it and the bounds failure, if any.
void check(const(short)[] r0, const(ubyte)[] g0, float gain, float tm, size_t dlen, int layout)
{
    enum pad = 64;
    auto buf = new ubyte[](pad + r0.length * 2 + pad + g0.length + pad + 2 * n + pad + 64);
    foreach (ref b; buf)
        b = cast(ubyte) rnd();
    size_t ro = pad, go = ro + r0.length * 2 + pad, dO = go + g0.length + pad;
    final switch (layout)
    {
        case 0: break;
        case 1: dO = ro + 7; break;                          // dst over r, ahead
        case 2: dO = go + g0.length - 13; if (g0.length < 13) dO = go; break; // dst over the end of g
        case 3: dO = ro + 64; break;                         // dst over r, further ahead
    }
    if (dO + dlen > buf.length)
        dO = buf.length - dlen;
    auto rr = cast(short[]) buf[ro .. ro + r0.length * 2];
    rr[] = r0[];
    buf[go .. go + g0.length] = g0[];
    Tile t = Tile(rr, buf[go .. go + g0.length], gain, tm);
    auto dst = buf[dO .. dO + dlen];
    ulong failed;
    try
        verPackDetail(&t, dst);
    catch (Throwable e)
        failed = 1 + e.line;
    mix(buf);
    mix(failed);
    ++cases;
}

void main(string[] args)
{
    auto r = new short[](n);
    auto g = new ubyte[](n);
    static immutable short[] edges = [0, 1, -1, 32767, -32768, 32766, -32767, 16383, -16383, 64, -64, 63, -63, 65, -65, 129, -129];
    if (args.length > 1 && args[1] == "bench")
    {
        import core.time : MonoTime;
        import std.stdio : writefln;
        foreach (i; 0 .. n) { r[i] = cast(short) rnd(); g[i] = cast(ubyte) rnd(); }
        auto dst = new ubyte[](2 * n);
        Tile t = Tile(r, g), t0 = Tile(r, null);
        // through a pointer, so that the function measured is not a copy inlined here
        auto pack = &verPackDetail;
        foreach (which, tp; [&t, &t0])
        {
            long best = long.max;
            foreach (rep; 0 .. 1000)
            {
                const a = MonoTime.currTime;
                pack(tp, dst);
                const ns = (MonoTime.currTime - a).total!"nsecs";
                if (ns < best)
                    best = ns;
            }
            writefln("%-8s %8.2f us per call", which ? "g empty" : "g", best / 1000.0);
        }
        return;
    }
    const float[] specials = [float.nan, -float.nan, float.infinity, -float.infinity, -0.0f, 0.0f,
        fbits(1), fbits(0x8000_0001), fbits(0x007f_ffff), float.min_normal, float.max, -float.max,
        1, -1, 127, 1 / 127.0f, 0.5f / 127, 127.5f, 1e-3f, 3e38f, fbits(0x3f80_0001), fbits(0x7fc0_1234)];
    foreach (set; 0 .. 3)
    {
        foreach (i; 0 .. n)
        {
            final switch (set)
            {
                case 0: r[i] = cast(short) rnd(); g[i] = cast(ubyte) rnd(); break;
                case 1: r[i] = edges[rnd() % edges.length]; g[i] = (rnd() & 1) ? 0 : 255; break;
                case 2: r[i] = cast(short)(rnd() % 600 - 300); g[i] = cast(ubyte)(rnd() % 3 + 126); break; // around the clamps
            }
        }
        foreach (gain; [1.0f, 0.5f, 127.0f, 1.0f / 127, 254.0f, -1.0f])
            foreach (tm; [1 / 16383.0f, 1.0f / 127, 1.0f, -1 / 16383.0f, 0.5f / 127, 0.0f])
            {
                check(r, g, gain, tm, 2 * n, 0);
                check(r, [], gain, tm, 2 * n, 0);
            }
        foreach (k; 0 .. specials.length)
            foreach (l; 0 .. specials.length)
                if ((k + 3 * l + set) % 7 == 0)
                {
                    check(r, g, specials[k], specials[l], 2 * n, 0);
                    check(r, [], specials[k], specials[l], 2 * n, 0);
                }
    }
    foreach (k; 0 .. 6)
        check(r, g, fbits(cast(uint) rnd()), fbits(cast(uint) rnd()), 2 * n, 0);
    // short arrays: a bounds failure part way, the stores before it made
    foreach (len; [0, 1, 3, 4, 5, 1000, n - 1])
    {
        check(r[0 .. len], g, 1, 1 / 16383.0f, 2 * n, 0);
        check(r, g[0 .. len], 1, 1 / 16383.0f, 2 * n, 0);
        check(r, g, 1, 1 / 16383.0f, len * 2, 0);
    }
    check(r, g, 1, 1 / 16383.0f, 2 * n + 1, 0);
    check(r, g, 1, 1 / 16383.0f, 2 * n - 1, 0);
    foreach (layout; 1 .. 4)
    {
        check(r, g, 1, 1 / 16383.0f, 2 * n, layout);
        check(r, [], 1, 1 / 16383.0f, 2 * n, layout);
        check(r, g, 0.5f, 1.0f / 127, 2 * n, layout);
    }
    import std.stdio : writefln;
    writefln("%s cases %016x", cases, hash);
}
