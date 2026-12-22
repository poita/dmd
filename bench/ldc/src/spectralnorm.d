/// spectral norm: int to double conversion, division, nested loops over slices
import bench;
import core.math : sqrt;
nothrow @nogc:

enum N = 400;
__gshared double[] u, v, w;

extern(C) void setup() { u = array!double(N); v = array!double(N); w = array!double(N); }

double a(int i, int j) @safe { return 1.0 / ((i + j) * (i + j + 1) / 2 + i + 1); }

void mulAv(const double[] x, double[] r) @safe
{
    foreach (i; 0 .. r.length)
    {
        double s = 0;
        foreach (j; 0 .. x.length) s += a(cast(int)i, cast(int)j) * x[j];
        r[i] = s;
    }
}
void mulAtv(const double[] x, double[] r) @safe
{
    foreach (i; 0 .. r.length)
    {
        double s = 0;
        foreach (j; 0 .. x.length) s += a(cast(int)j, cast(int)i) * x[j];
        r[i] = s;
    }
}

extern(C) ulong kernel()
{
    foreach (ref x; u) x = 1;
    foreach (i; 0 .. 10)
    {
        mulAv(u, w); mulAtv(w, v);
        mulAv(v, w); mulAtv(w, u);
    }
    double vBv = 0, vv = 0;
    foreach (i; 0 .. N) { vBv += u[i] * v[i]; vv += v[i] * v[i]; }
    return bits(sqrt(vBv / vv));
}
