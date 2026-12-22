/// float matrix multiply over a flat slice, i-k-j order (vectorisable, multiply-add of a row)
import bench;
nothrow @nogc:

enum N = 160;
__gshared float[] a, b, c;

extern(C) void setup()
{
    Rng r;
    a = array!float(N * N); b = array!float(N * N); c = array!float(N * N);
    foreach (ref x; a) x = cast(float)r.unit();
    foreach (ref x; b) x = cast(float)r.unit();
}

void mul(float[] c, const float[] a, const float[] b, size_t n) @safe
{
    c[] = 0;
    foreach (i; 0 .. n)
        foreach (k; 0 .. n)
        {
            const f = a[i * n + k];
            auto row = c[i * n .. (i + 1) * n];
            auto src = b[k * n .. (k + 1) * n];
            foreach (j; 0 .. n) row[j] += f * src[j];
        }
}

extern(C) ulong kernel()
{
    mul(c, a, b, N);
    ulong h;
    foreach (x; c) h = h * 31 + bits(x);
    return h;
}
