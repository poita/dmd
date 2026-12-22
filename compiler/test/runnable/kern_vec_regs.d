// DISABLED: win32 linux32 freebsd32 openbsd32 hurd32
// REQUIRED_ARGS: -boundscheck=off
// Vectorised loops (see kern_vec.d) on special values, and with more vectors than there are registers
import core.math : fabs, sqrt;

void unary(float[] a, float[] s, float[] g, const(float)[] x)
{
    foreach (i; 0 .. a.length) { a[i] = fabs(x[i]); s[i] = sqrt(x[i]); g[i] = -x[i]; }
}

void ints(int[] t, int[] o, const(float)[] x)
{
    foreach (i; 0 .. o.length)
    {
        t[i] = cast(int)x[i];
        int a = cast(int)x[i];
        if (a > x[i]) a -= 1;
        o[i] = a;
    }
}

// the floors are stored last: they and the 12 factors do not all have a register
void many(int[] o, float[] f, const(float)[] x, const(float)[] y,
    float a, float b, float c, float d, float e, float g, float h, float j, float k, float l, float m, float n)
{
    foreach (i; 0 .. o.length)
    {
        const t = x[i] * a + b, u = y[i] * c + d;
        int p = cast(int)t; if (p > t) p -= 1;
        int q = cast(int)u; if (u < q) q -= 1;
        const v = (x[i] * e + g) * (y[i] * h + j) / (x[i] * k + l) - (y[i] * m + n);
        f[i] = ((t - p) * a + (u - q) * b) * ((t + e) * (u + g) + (v + h) * (t + j)) + ((v + k) * (u + l) - (v + m) * (t + n)) * (c + v * d);
        o[i] = p;
    }
}

pragma(inline, false):
float one(int what, float x) { return what == 0 ? fabs(x) : what == 1 ? sqrt(x) : -x; }
int trunc(float x) { return cast(int)x; }
int floor(float x) { int a = cast(int)x; if (a > x) a -= 1; return a; }
int floorD(double x) { int a = cast(int)x; if (a > x) a -= 1; return a; }
long floorL(double x) { long a = cast(long)x; if (a > x) a -= 1; return a; }
float manyRef(float x, float y, float a, float b, float c, float d, float e, float g, float h, float j, float k, float l, float m, float n)
{
    const t = x * a + b, u = y * c + d;
    const p = floor(t), q = floor(u);
    const v = (x * e + g) * (y * h + j) / (x * k + l) - (y * m + n);
    return ((t - p) * a + (u - q) * b) * ((t + e) * (u + g) + (v + h) * (t + j)) + ((v + k) * (u + l) - (v + m) * (t + n)) * (c + v * d);
}

uint bits(float x) { return x != x ? 0x7FC0_0000 : *cast(uint*)&x; }

void main()
{
    static immutable float[16] special = [0.0f, -0.0f, 1.0f, -1.0f, 0.5f, -0.5f, -1.5f, 7.0f, float.nan, float.infinity,
        -float.infinity, 1e-40f, -1e-40f, 2147483520.0f, -2147483648.0f, -8388607.5f];
    foreach (n; 0 .. 17)
        foreach (r; 0 .. 16)
        {
            float[16] x, y, a, s, g, f;
            int[16] t, o;
            foreach (k; 0 .. 16) { x[k] = special[(k + r) & 15]; y[k] = (k * 5 + r) * 0.37f - 9; }
            unary(a[0 .. n], s[0 .. n], g[0 .. n], x[0 .. n]);
            foreach (k; 0 .. n)
            {
                assert(bits(a[k]) == bits(one(0, x[k])));
                assert(bits(s[k]) == bits(one(1, x[k])));
                assert(bits(g[k]) == bits(one(2, x[k])));
            }
            // (what an int cannot hold and NaN give is up to the target)
            foreach (ref v; x) if (!(fabs(v) < 2147483648.0f)) v = -3.25f;
            ints(t[0 .. n], o[0 .. n], x[0 .. n]);
            foreach (k; 0 .. n) { assert(t[k] == trunc(x[k])); assert(o[k] == floor(x[k])); }
            foreach (k; 0 .. 16) x[k] = (k * 3 + r) * 0.61f - 11;
            many(o[0 .. n], f[0 .. n], x[0 .. n], y[0 .. n], 1.5f, 0.3f, -0.7f, 2.0f, 0.9f, 1.1f, -1.2f, 0.4f, 0.2f, 40.0f, 0.6f, -2.5f);
            foreach (k; 0 .. n)
            {
                assert(o[k] == floor(x[k] * 1.5f + 0.3f));
                assert(bits(f[k]) == bits(manyRef(x[k], y[k], 1.5f, 0.3f, -0.7f, 2.0f, 0.9f, 1.1f, -1.2f, 0.4f, 0.2f, 40.0f, 0.6f, -2.5f)));
            }
        }
    assert(floor(-0.5f) == -1 && floor(-1.0f) == -1 && floor(2.75f) == 2 && floor(-0.0f) == 0);
    assert(floorD(-0.5) == -1 && floorD(-7.0) == -7 && floorD(1e9 + 0.5) == 1_000_000_000);
    assert(floorL(-0.5) == -1 && floorL(-1e15 - 0.5) == -1_000_000_000_000_001 && floorL(4.0) == 4);
}
