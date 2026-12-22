// REQUIRED_ARGS: -O
// PERMUTE_ARGS: -inline -release -boundscheck=off
/* Functions that the kernel backend's loop and memory optimizations change a lot (see
 * dmd/backend/kern): what they return at run time has to be what the interpreter finds.
 */
import core.stdc.stdio : printf;

void check(alias f, args...)(int line = __LINE__)
{
    enum want = f(args);            // (interpreted)
    typeof(args) a = args;
    static __gshared typeof(args) opaque;
    foreach (i, ref x; opaque) x = a[i];
    const got = f(opaque);
    if (got != want) { printf("%s, line %d\n", __traits(identifier, f).ptr, line); assert(0); }
}

void ensure(bool ok, int line = __LINE__)
{
    if (!ok) { printf("line %d\n", line); assert(0); }
}

pragma(inline, false):

// ---- loops of which the first round is done apart, and values used after them

int filterLike(int n)
{
    bool started; int sum, last = -1;
    for (int i = 0; i < n; i++)
    {
        if (!started) { sum = 7; started = true; }
        if (i & 1) continue;
        sum += i * 3; last = i;
    }
    return started ? sum * 1000 + last : -5;
}

int twoFlags(int n, int m)
{
    bool a, b; int r = 1;
    foreach (i; 0 .. n)
    {
        if (!a && i >= m) a = true;
        if (a && !b) { b = true; r += 100; }
        r = r * 3 + (a ? 1 : 2) + (b ? 4 : 0);
    }
    return r + (a ? 1 : 0) + (b ? 2 : 0);
}

int afterLoop(int n)
{
    int prev = 5, cur = 9, i;
    for (i = 0; i < n; i++) { const t = cur; cur = cur * 2 - prev + i; prev = t; }
    return prev * 7 + cur * 3 + i;
}

// ---- values kept from the round before, and memory that overlaps

int levenshtein(string a, string b)
{
    int[32] row;
    foreach (j; 0 .. b.length + 1) row[j] = cast(int)j;
    foreach (i; 0 .. a.length)
    {
        int diag = row[0];
        row[0] = cast(int)i + 1;
        foreach (j; 0 .. b.length)
        {
            const up = row[j + 1];
            int best = diag + (a[i] != b[j]);
            if (up + 1 < best) best = up + 1;
            if (row[j] + 1 < best) best = row[j] + 1;
            row[j + 1] = best;
            diag = up;
        }
    }
    return row[b.length];
}

int smear(int shift, int n)
{
    int[40] m;
    foreach (i, ref x; m) x = cast(int)i * 5 + 1;
    foreach (i; 0 .. n) m[i + shift] = m[i] + (i ? m[i + shift - 1] : 0);
    int h;
    foreach (x; m) h = h * 31 + x;
    return h;
}

struct Counter { int total, max; int[8] bins; }
int members(int n)
{
    Counter c;
    foreach (i; 0 .. n)
    {
        c.total += i;
        if (c.total > c.max) c.max = c.total;
        c.bins[c.total & 7]++;
        c.total ^= c.bins[i & 7];
    }
    int h = c.total * 3 + c.max;
    foreach (b; c.bins) h = h * 7 + b;
    return h;
}

// ---- products of counters and values from before the loop

long products(int n, int k)
{
    long s;
    foreach (i; 0 .. n)
        foreach (j; 0 .. n)
            s = s * 3 + cast(long)i * k + cast(long)j * 12 + i * 40L;
    return s;
}

double matmul(int n)
{
    double[49] a, b, c;
    foreach (i; 0 .. n * n) { a[i] = i * 0.5 - 3; b[i] = 4 - i * 0.25; }
    foreach (i; 0 .. n) foreach (j; 0 .. n)
    {
        double s = 0;
        foreach (k; 0 .. n) s += a[i * n + k] * b[k * n + j];
        c[i * n + j] = s;
    }
    double t = 0;
    foreach (i; 0 .. n * n) t = t * 0.5 + c[i];
    return t;
}

long smallMul(long x)
{
    long h;
    static foreach (c; [3, 5, 6, 7, 9, 10, 11, 12, 15, 17, 18, 20, 24, 25, 27, 31, 33, 36, 40, 45, 63, 65, 72, 81, 96, 100, 127, 129, -1, -3, -8])
        h = h * 1000003 + x * c;
    return h;
}
int smallMulInt(int x)
{
    int h;
    static foreach (c; [3, 5, 6, 7, 9, 10, 12, 15, 17, 20, 24, 27, 31, 33, 40, 45, 63, 72, 81, 129, -3])
        h = (h ^ (x * c)) * 16777619 + ((x + c) << 2);
    return h;
}

// ---- what comparisons show about ranges

int isBig(uint u)
{
    int r;
    if (u == 3499211612u) r |= 1;
    if (u > 0x7FFF_FFFF) r |= 2;
    if (u >= 0x8000_0000u && u != 0xFFFF_FFFFu) r |= 4;
    if (u < 10) { if (u < 20) r |= 8; if (u > 30) r |= 16; }
    if (cast(int)u < 0) { if (cast(int)u < 5) r |= 32; if (u < 5) r |= 64; }
    return r;
}

int utf8Length(dchar c)
{
    if (c <= 0x7F) return 1;
    if (c <= 0x7FF) return 2;
    if (c <= 0xFFFF) return 3;
    if (c <= 0x10FFFF) return 4;
    return -1;
}

int wraps(int start, int step, int n)
{
    int r, i = start;
    foreach (_; 0 .. n)
    {
        if (i < 0) r = r * 3 + 1;
        if (i > 100) r = r * 5 + 2;
        i += step;
    }
    return r ^ i;
}

uint fixedTable(int n)
{
    uint[64] w;
    foreach (i; 0 .. 16) w[i] = i * 0x9E3779B9u;
    foreach (i; 16 .. 64) w[i] = w[i - 16] + (w[i - 15] >>> 3) + w[i - 7] + (w[i - 2] ^ 5);
    uint h;
    foreach (i; 0 .. n) h = (h << 5 | h >>> 27) ^ w[i & 63];
    return h;
}

struct Two { int a, b; }
int pairs(int x, int y)
{
    const Two[3] t = [Two(x, y), Two(x * x, y * y * y), Two(-1, 1)];
    int r;
    if (t[0] == Two(1, 1)) r |= 1;
    if (t[1] == Two(4, 8)) r |= 2;
    if (t[1].a == 4 && t[1].b != 8) r |= 4;
    if (t[2] == Two(-1, 1)) r |= 8;
    return r;
}

int stringSwitch(wstring s)
{
    switch (s)
    {
        case "\u0100"w: return 1;
        case "a"w: return 2;
        case "ab"w: return 3;
        case "zebra"w: return 4;
        default: return 5;
    }
}

// ---- large constants and tables in loops

immutable uint[16] table = () { uint[16] t; foreach (i, ref x; t) x = cast(uint)(i * i * 0x1234567 + 0xABCDEF); return t; }();
ulong hashes(int n)
{
    ulong h = 0xcbf29ce484222325;
    foreach (i; 0 .. n)
    {
        h ^= table[i & 15]; h *= 0xff51afd7ed558ccd; h ^= h >>> 33;
        h *= 0xc4ceb9fe1a85ec53; h += table[h & 15];
    }
    return h;
}

/// A table read at any index in a loop, and at a fixed one where the loop is not passed (checked in main)
private __gshared uint[16] globals;
int tableElsewhere(int n, int k)
{
    int r = k;
    if (k > 2) r += globals[0];
    else foreach (i; 0 .. n) r = r * 3 + globals[(i + k) & 15];
    return r;
}

// ---- neighbouring stores as vectors

struct Mat4 { float[4][4] m = 0; }
float[4] rows(int seed)
{
    Mat4 a, b, r;
    foreach (i; 0 .. 4) foreach (j; 0 .. 4) { a.m[i][j] = i * 4 + j + seed; b.m[i][j] = (i ^ j) - seed; }
    foreach (i; 0 .. 4) foreach (j; 0 .. 4)
    {
        float s = 0;
        foreach (k; 0 .. 4) s += a.m[i][k] * b.m[k][j];
        r.m[i][j] = s;
    }
    float[4] o = 0;
    foreach (i; 0 .. 4) foreach (j; 0 .. 4) o[j] = o[j] * 0.5f + r.m[i][j];
    return o;
}

/// The rows overlap: each element depends on the one stored just before
float overlapping(int at)
{
    float[12] f;
    foreach (i, ref x; f) x = i + 1;
    float* p = &f[at], q = &f[1];
    p[0] = q[0] * 2 + 1; p[1] = q[1] * 2 + 1; p[2] = q[2] * 2 + 1; p[3] = q[3] * 2 + 1;
    float h = 0;
    foreach (x; f) h = h * 1.5f + x;
    return h;
}

double[2] doubles(double x, double y)
{
    double[2] a = [x, y], b = [y, x], r;
    r[0] = (a[0] - b[0]) * 3 / a[0]; r[1] = (a[1] - b[1]) * 3 / a[1];
    a[0] = r[0] + b[0] * x; a[1] = r[1] + b[1] * x;
    return a;
}

int zeroed(int v)
{
    long[8] z = v; int[4] w = v;
    z[0] = 0; z[1] = 0; z[2] = 0; z[3] = 0; w[0] = 0; w[1] = 0; w[2] = 0; w[3] = 0;
    long s;
    foreach (i, x; z) s = s * 3 + x + i;
    foreach (x; w) s = s * 5 + x;
    return cast(int)s;
}

/// Mixed operand orders, one lane also used elsewhere
float lanes(float x)
{
    float[4] a = [x, x + 1, x + 2, x + 3], r = void, s = void;
    r[0] = a[0] * x + 1; r[1] = 1 + a[1] * x; r[2] = x * a[2] + 1; r[3] = 1 + x * a[3];
    const extra = a[1] - r[1];
    s[0] = -(r[0] - a[0]); s[1] = -(r[1] - a[1]); s[2] = -(r[2] - a[2]); s[3] = -(r[3] - a[3]);
    return ((s[0] * 2 + s[1]) * 2 + s[2]) * 2 + s[3] + extra;
}

/// Reductions and a check in a vectorised loop
long reduce(int n)
{
    int[50] a; uint[50] b;
    foreach (i; 0 .. n) { a[i] = i * i - 40 * i; b[i] = i * 77777777u; }
    int sum, mx = int.min; uint x; long wide;
    foreach (i; 0 .. n) sum += a[i];
    foreach (i; 0 .. n) if (a[i] > mx) mx = a[i];
    foreach (i; 0 .. n) x ^= b[i];
    foreach (i; 0 .. n) wide += b[i];
    return wide * 5 + sum * 3 + mx + x;
}

/// Memory is read again after a call
__gshared int counter;
int bump() { return ++counter; }
int rereads(int n)
{
    counter = 0;
    int s;
    foreach (i; 0 .. n) { s += counter; bump(); s = s * 2 + counter; }
    return s;
}

void main()
{
    static foreach (n; [0, 1, 2, 9]) { check!(filterLike, n)(); check!(afterLoop, n)(); check!(members, n * 5)(); check!(fixedTable, n * 11)(); check!(hashes, n)(); }
    check!(twoFlags, 6, 0)(); check!(twoFlags, 6, 3)(); check!(twoFlags, 6, 9)(); check!(twoFlags, 0, 0)();
    check!(levenshtein, "kitten", "sitting")(); check!(levenshtein, "", "abc")(); check!(levenshtein, "flaw", "")(); check!(levenshtein, "intention", "execution")();
    static foreach (s; [1, 2, 3, 4, 5, 9]) { check!(smear, s, 30)(); check!(smear, s, 1)(); }
    check!(products, 7, 11)(); check!(products, 3, -5)(); check!(products, 1, int.max)();
    static foreach (n; [1, 2, 3, 7]) check!(matmul, n)();
    static foreach (x; [0L, 1L, -7L, 123456789012L, long.min]) check!(smallMul, x)();
    static foreach (x; [0, 1, -7, 123456789, int.min]) check!(smallMulInt, x)();
    static foreach (u; [0u, 9u, 10u, 31u, 0x7FFF_FFFFu, 0x8000_0000u, 3499211612u, uint.max]) check!(isBig, u)();
    static foreach (c; [0x7F, 0x80, 0x7FF, 0x800, 0xFFFF, 0x10000, 0x10FFFF, 0x110000]) ensure(utf8Length(cast(dchar)c) == (c <= 0x7F ? 1 : c <= 0x7FF ? 2 : c <= 0xFFFF ? 3 : c <= 0x10FFFF ? 4 : -1));
    check!(wraps, int.max - 20, 7, 9)(); check!(wraps, int.min + 5, -3, 6)(); check!(wraps, -4, 60, 5)();
    check!(pairs, 1, 1)(); check!(pairs, 2, 2)(); check!(pairs, 2, 3)();
    static foreach (s; ["\u0100"w, "a"w, "ab"w, "ac"w, "zebra"w, ""w, "longer text"w]) check!(stringSwitch, s)();
    check!(rows, 0)(); check!(rows, 3)();
    static foreach (at; [0, 1, 2, 3, 4, 5, 8]) check!(overlapping, at)();
    check!(doubles, 1.5, -2.25)();
    check!(zeroed, 3)(); check!(lanes, 1.25f)();
    static foreach (n; [0, 1, 7, 8, 9, 33, 50]) check!(reduce, n)();
    foreach (i, ref x; globals) x = cast(uint)i + 10;
    ensure(tableElsewhere(3, 5) == 15 && tableElsewhere(3, 0) == 10 * 9 + 11 * 3 + 12);
    const r = rereads(5);
    int s, k;
    foreach (i; 0 .. 5) { s += k; k++; s = s * 2 + k; }
    ensure(r == s);
    printf("Success\n");
}
