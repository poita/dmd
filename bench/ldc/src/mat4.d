/// 4x4 float matrices: small constant loops over static arrays, returned by value
import bench;
nothrow @nogc:
struct Mat4
{
nothrow @nogc @safe:
    float[4][4] m = 0;
    Mat4 opBinary(string op : "*")(ref const Mat4 o) const
    {
        Mat4 r;
        foreach (i; 0 .. 4) foreach (j; 0 .. 4) { float s = 0; foreach (k; 0 .. 4) s += m[i][k] * o.m[k][j]; r.m[i][j] = s; }
        return r;
    }
    float[4] opBinary(string op : "*")(ref const float[4] v) const
    {
        float[4] r = 0;
        foreach (i; 0 .. 4) foreach (k; 0 .. 4) r[i] += m[i][k] * v[k];
        return r;
    }
}
__gshared Mat4[] bones, parents, outm; __gshared float[4][] pts;
extern(C) void setup()
{
    Rng r; bones = array!Mat4(256); parents = array!Mat4(256); outm = array!Mat4(256); pts = array!(float[4])(4096);
    foreach (arr; [0, 1]) foreach (ref b; arr ? bones : parents) foreach (ref row; b.m) foreach (ref x; row) x = cast(float)(r.unit() - 0.5);
    foreach (ref p; pts) { foreach (ref x; p) x = cast(float)r.unit(); p[3] = 1; }
}
extern(C) ulong kernel()
{
    foreach (k; 0 .. 60) foreach (i; 0 .. bones.length) outm[i] = parents[i] * bones[i];
    float sum = 0;
    foreach (k; 0 .. 20) foreach (i, ref p; pts) { const q = outm[i & 255] * p; sum += q[0] * q[1] + q[2]; }
    return bits(sum);
}
