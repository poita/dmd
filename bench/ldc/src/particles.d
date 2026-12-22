/// structure-of-arrays particle update, element-wise float maps (vectorisable)
import bench;
nothrow @nogc:

enum N = 4096;
__gshared float[] px, py, vx, vy, m;

extern(C) void setup() { px = array!float(N); py = array!float(N); vx = array!float(N); vy = array!float(N); m = array!float(N); }

void step(float[] px, float[] py, float[] vx, float[] vy, const float[] m, float dt) @trusted
{
    foreach (i; 0 .. px.length)
    {
        const ax = -px.ptr[i] * m.ptr[i], ay = -py.ptr[i] * m.ptr[i] - 9.8f;
        vx.ptr[i] += ax * dt; vy.ptr[i] += ay * dt;
        px.ptr[i] += vx.ptr[i] * dt; py.ptr[i] += vy.ptr[i] * dt;
    }
}

extern(C) ulong kernel()
{
    foreach (i; 0 .. N) { px[i] = i * 0.5f; py[i] = N - i; vx[i] = 0; vy[i] = 1; m[i] = 1 + (i & 7) * 0.25f; }
    foreach (s; 0 .. 400) step(px, py, vx, vy, m, 0.01f);
    ulong h;
    foreach (i; 0 .. N) h = h * 31 + bits(px[i]) + bits(vy[i]);
    return h;
}
