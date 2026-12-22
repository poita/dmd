/// double matrix multiply with a scalar dot product in the inner loop (strided load, not vectorisable in order)
import bench;
nothrow @nogc:

enum N = 160;
__gshared double[] a, b, c;

extern(C) void setup()
{
    Rng r;
    a = array!double(N * N); b = array!double(N * N); c = array!double(N * N);
    foreach (ref x; a) x = r.unit();
    foreach (ref x; b) x = r.unit();
}

void mul(double[] c, const double[] a, const double[] b, size_t n)
{
    foreach (i; 0 .. n)
        foreach (j; 0 .. n)
        {
            double s = 0;
            foreach (k; 0 .. n) s += a[i * n + k] * b[k * n + j];
            c[i * n + j] = s;
        }
}

extern(C) ulong kernel()
{
    mul(c, a, b, N);
    ulong h;
    foreach (x; c) h = h * 31 + bits(x);
    return h;
}
