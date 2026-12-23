// PERMUTE_ARGS:
// REQUIRED_ARGS: -O
// Each function here runs in CTFE and in the program, which have to agree (DMD_KERN=1 and the old backend)

pragma(inline, false):

// ---- narrow values
int signOf(ubyte b) { return cast(byte)b; }
int lowBits(uint x) { return cast(byte)(x & 0xF0) + cast(short)(x & 0xFF00); }
ulong narrowAnd(ulong x) { return cast(ubyte)(x & 0x1FF) + cast(ushort)(x & 0x1_FFFF); }

// ---- unsigned division by constants above half the range
uint bigDiv32(uint x) { return x / 0x8000_0003u + 2 * (x / 0xFFFF_FFFFu) + 4 * (x % 0xC000_0001u); }
ulong bigDiv64(ulong x) { return x / 0x8000_0000_0000_0003UL + 2 * (x / ulong.max) + 4 * (x % 0xC000_0000_0000_0001UL); }

// ---- divisibility without a division
uint divisible(int x, uint u, long l, ulong q)
{
    uint r;
    if (x % 3 == 0) r |= 1;
    if (x % 12 == 0) r |= 2;
    if (x % -7 == 0) r |= 4;
    if (u % 10 == 0) r |= 8;
    if (u % 641 != 0) r |= 16;
    if (l % 15 == 0) r |= 32;
    if (l % 1000 != 0) r |= 64;
    if (q % 6 == 0) r |= 128;
    if (x % 8 == 0) r |= 256;
    if (l % 16 != 0) r |= 512;
    return r;
}

// ---- switches
int wideCases(long x)
{   // dense, but not within 32 bits
    switch (x)
    {
        case 0x1_0000_0000: return 1;
        case 0x1_0000_0001: return 2;
        case 0x1_0000_0002: return 3;
        case 0x1_0000_0003: return 4;
        case 0x1_0000_0004: return 5;
        case 0x1_0000_0005: return 6;
        case 0x1_0000_0006: return 7;
        case 0x1_0000_0007: return 8;
        default: return 0;
    }
}
int runs(int c)
{
    switch (c)
    {
        case '0': .. case '9': return 1;
        case 'a': .. case 'z': case 'A': .. case 'Z': case '_': return 2;
        case ' ': case '\t': case '\n': case '\r': return 3;
        case '"': return 4;
        case '{': return 5;
        case '}': return 6;
        default: return 0;
    }
}
int sparse(int x)
{
    switch (x)
    {
        case -2_000_000_000: return 1;
        case -5: return 2;
        case 7: return 3;
        case 1000: return 4;
        case 1001: return 5;
        case 70_000: return 6;
        case 9_000_000: return 7;
        case int.max: return 8;
        default: return 0;
    }
}

// ---- memory updated in place
uint inPlace(uint n)
{
    uint[8] a = [1, 2, 3, 4, 5, 6, 7, 8];
    ubyte[8] b = [250, 251, 252, 253, 254, 255, 0, 1];
    foreach (i; 0 .. n)
    {
        a[i & 7] += i; a[(i + 1) & 7] ^= a[i & 7]; a[(i + 2) & 7] <<= 1;
        b[i & 7] += 3; b[(i + 3) & 7] -= cast(ubyte)i; b[(i + 5) & 7] |= 1;
    }
    uint r;
    foreach (i; 0 .. 8) r = r * 31 + a[i] + b[i];
    return r;
}

// ---- small counted loops
uint count(const(ubyte)[] s, ubyte c) { uint n; foreach (x; s) n += x == c; return n; }
uint hash(const(ubyte)[] s) { uint h = 5381; foreach (x; s) h = h * 33 ^ x; return h; }
ulong carry(const(uint)[] a, uint m) { ulong c, r; foreach (x; a) { c += cast(ulong)x * m; r = r * 7 + cast(uint)c; c >>= 32; } return r + c; }
int stepTwo(const(int)[] a) { int r; for (size_t i = 1; i < a.length; i += 2) r = r * 3 + a[i]; return r; }
int downTo(const(int)[] a) { int r; for (size_t i = a.length; i-- > 0;) r = r * 5 - a[i]; return r; }
int extremes(const(int)[] a) { int lo = int.max, hi = int.min; foreach (x; a) { if (x < lo) lo = x; if (x > hi) hi = x; } return lo * 3 + hi; }
uint extremesU(const(uint)[] a) { uint lo = uint.max, hi = 0; foreach (x; a) { lo = x < lo ? x : lo; hi = x > hi ? x : hi; } return lo * 3 + hi; }
int filtered(const(int)[] a) { int n, s; foreach (x; a) if (x & 1) { n++; if (x % 3 == 0) s += x; } return n * 1000 + s; }

// ---- neighbouring loads and stores (AArch64 does two at once)
struct V { double x, y, z; int a, b, c, d; }
double[4] pairs(int k)
{
    V[2] v;
    v[0] = V(1, 2, 3, 4, 5, 6, 7);
    foreach (i; 0 .. k)
    {
        const t = v[i & 1];
        v[~i & 1].x = t.y + 1; v[~i & 1].z = t.x; v[~i & 1].y = t.z - 1;
        v[~i & 1].b = t.a; v[~i & 1].d = t.b + 1; v[~i & 1].a = t.d; v[~i & 1].c = t.c ^ i;
    }
    double[4] r;
    r[2] = v[0].x + v[1].a; r[0] = v[1].y + v[0].b; r[1] = v[0].z + v[1].c; r[3] = v[1].z + v[0].d;
    return r;
}

ulong all(int seed)
{
    ulong h = 1;
    void add(ulong x) { h = (h ^ x) * 0x100_0000_01B3; }
    uint s = seed * 2654435761u + 12345;
    uint next() { s = s * 1664525 + 1013904223; return s ^ (s >> 15); }
    foreach (k; 0 .. 24)
    {
        const u = next(), w = next();
        const ulong q = (cast(ulong)u << 32) | w;
        add(signOf(cast(ubyte)u)); add(lowBits(u)); add(narrowAnd(q));
        add(bigDiv32(u)); add(bigDiv64(q));
        add(divisible(k * 6 - 84, u % 20 * 5, k * 15 - 60, q % 50 * 3)); add(divisible(cast(int)u, w, cast(long)q, q));
        add(wideCases(0xFFFF_FFFFL + k % 11)); add(wideCases(k)); add(runs(k * 6)); add(runs(u & 127));
    }
    foreach (x; [-2_000_000_000, -5, 7, 1000, 1001, 70_000, 9_000_000, int.max, 0, -6, 999, 1002, int.min]) add(sparse(x));
    int[37] a; uint[37] b; ubyte[37] c;
    foreach (i; 0 .. 37) { a[i] = cast(int)next() >> (i & 15); b[i] = next(); c[i] = next() & 3; }
    foreach (n; 0 .. 38)
    {
        add(inPlace(n)); add(count(c[0 .. n], 2)); add(hash(c[0 .. n])); add(carry(b[0 .. n], seed | 0x8000_0001));
        add(stepTwo(a[0 .. n])); add(downTo(a[0 .. n])); add(extremes(a[0 .. n])); add(extremesU(b[0 .. n])); add(filtered(a[0 .. n]));
        foreach (x; pairs(n)) add(cast(long)x);
    }
    return h;
}

enum ulong[3] expected = [all(1), all(77), all(-5)];
static assert(wideCases(0x1_0000_0003) == 4 && runs('q') == 2 && sparse(1001) == 5);

void main()
{
    if (all(1) != expected[0]) assert(0);     // also with -release
    if (all(77) != expected[1]) assert(0);
    if (all(-5) != expected[2]) assert(0);
}
