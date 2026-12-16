// DISABLED: win32 linux32 freebsd32 openbsd32 hurd32
// REQUIRED_ARGS: -boundscheck=off
// Loops the kernel vectorises on AArch64 (element-wise maps), checked against per-element calls

void mix(float[] p, float[] q, const(float)[] u, const(float)[] v, float k1, float k2, float s)
{
    foreach (i; 0 .. p.length)
    {
        p[i] = (u[i] * k1 + v[i] * k2) * s;
        q[i] = (u[i] * k2 - v[i] * k1) / s;
    }
}
pragma(inline, false) float mixP(float u, float v, float k1, float k2, float s) { return (u * k1 + v * k2) * s; }
pragma(inline, false) float mixQ(float u, float v, float k1, float k2, float s) { return (u * k2 - v * k1) / s; }

void conv(int[] o, float[] f, const(float)[] x, const(int)[] y)
{
    foreach (i; 0 .. o.length)
    {
        o[i] = cast(int)(x[i] * 3);
        f[i] = -(y[i] + x[i]);
    }
}
pragma(inline, false) int convO(float x) { return cast(int)(x * 3); }
pragma(inline, false) float convF(float x, int y) { return -(y + x); }

void floors(int[] o, const(float)[] x)
{
    foreach (i; 0 .. o.length) { int a = cast(int)x[i]; if (a > x[i]) a -= 1; o[i] = a; }
}
pragma(inline, false) int floorRef(float x) { int a = cast(int)x; if (a > x) a -= 1; return a; }

void accum(float[] g, float[] o, const(float)[] a, float amp)
{
    foreach (i; 0 .. o.length)
    {
        g[i] += amp * a[i];
        o[i] += amp / (1 + g[i] * g[i]);
    }
}

__gshared float[64] A, Bf, C, D, E, R1, R2;
__gshared int[64] I, J;
uint seed = 1;
float rnd() { seed = seed * 1103515245 + 12345; return ((seed >> 8) & 0xFFFF) / 4096.0f - 8; }
void fill() { foreach (k; 0 .. 64) { A[k] = rnd(); Bf[k] = rnd(); C[k] = rnd(); D[k] = rnd(); E[k] = rnd(); I[k] = cast(int)(rnd() * 100); } }

void main()
{
    foreach (n; 0 .. 24)
    {
        fill();
        mix(C[0 .. n], D[0 .. n], A[0 .. n], Bf[0 .. n], 0.3f, 0.7f, 0.5f);
        foreach (k; 0 .. n) { assert(C[k] == mixP(A[k], Bf[k], 0.3f, 0.7f, 0.5f)); assert(D[k] == mixQ(A[k], Bf[k], 0.3f, 0.7f, 0.5f)); }
        // the output overlaps an input: lanes must not see each other's results
        foreach (o; 0 .. 7)
        {
            fill();
            foreach (k; 0 .. 64) R1[k] = A[k];
            foreach (k; 0 .. n) { R1[o + k] = mixP(R1[k], Bf[k], 0.3f, 0.7f, 0.5f); R2[k] = mixQ(R1[k], Bf[k], 0.3f, 0.7f, 0.5f); }
            mix(A[o .. o + n], D[0 .. n], A[0 .. n], Bf[0 .. n], 0.3f, 0.7f, 0.5f);
            foreach (k; 0 .. 64) assert(A[k] == R1[k]);
            foreach (k; 0 .. n) assert(D[k] == R2[k]);
            fill();
            foreach (k; 0 .. 64) R1[k] = A[k];
            foreach (k; 0 .. n) R1[k] = mixP(R1[o + k], Bf[k], 0.3f, 0.7f, 0.5f);
            mix(A[0 .. n], D[0 .. n], A[o .. o + n], Bf[0 .. n], 0.3f, 0.7f, 0.5f);
            foreach (k; 0 .. 64) assert(A[k] == R1[k]);
        }
        fill();
        conv(J[0 .. n], C[0 .. n], A[0 .. n], I[0 .. n]);
        foreach (k; 0 .. n) { assert(J[k] == convO(A[k])); assert(C[k] == convF(A[k], I[k])); }
        floors(J[0 .. n], A[0 .. n]);
        foreach (k; 0 .. n) assert(J[k] == floorRef(A[k]));
        fill();
        foreach (k; 0 .. 64) { R1[k] = C[k]; R2[k] = D[k]; }
        foreach (k; 0 .. n) { R1[k] += 0.25f * A[k]; R2[k] += 0.25f / (1 + R1[k] * R1[k]); }
        accum(C[0 .. n], D[0 .. n], A[0 .. n], 0.25f);
        foreach (k; 0 .. 64) { assert(C[k] == R1[k]); assert(D[k] == R2[k]); }
        // in place: the same array read and written
        fill();
        foreach (k; 0 .. 64) R1[k] = C[k];
        foreach (k; 0 .. n) R1[k] += 0.5f * R1[k];
        accum(C[0 .. n], D[0 .. n], C[0 .. n], 0.5f);
        foreach (k; 0 .. 64) assert(C[k] == R1[k]);
    }
}
