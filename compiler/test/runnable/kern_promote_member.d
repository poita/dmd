// A local struct copied from memory, read through the address of a member (an inlined
// method of it), is held in registers (kernel backend).
struct Quant { float offset, scale; float decode(ushort q) const { return q / 65535.0f * scale + offset; } }
struct Heights
{
    ushort[] q; float[] f; Quant qt;
    float at(size_t i) const { return q.length ? qt.decode(q[i]) : f[i]; }
}
struct Grid { uint width; float cell; Heights h; }
struct Gen { int[8] pad; Grid* g; }
float fabs(float x) { return x < 0 ? -x : x; }

float worstSlope(ref const Gen gen, uint cx, uint cy)
{
    const w = gen.g.width;
    const k = gen.g.cell;
    const hs = gen.g.h;
    float worst = 0;
    foreach (y; cy * 4 .. (cy + 1) * 4)
        foreach (x; cx * 4 .. (cx + 1) * 4)
        {
            const a = hs.at(y * w + x), b = hs.at(y * w + x + 1);
            const c = hs.at((y + 1) * w + x), d = hs.at((y + 1) * w + x + 1);
            float dx = fabs(b - a), dx2 = fabs(d - c);
            float dy = fabs(c - a), dy2 = fabs(d - b);
            float sx = (dx2 > dx ? dx2 : dx) * k, sy = (dy2 > dy ? dy2 : dy) * k;
            const s = sx * sx + sy * sy;
            if (s > worst) worst = s;
        }
    return worst;
}

float slow(ref const Gen gen, uint cx, uint cy)
{
    const g = gen.g;
    float at(size_t i) { return g.h.q.length ? g.h.q[i] / 65535.0f * g.h.qt.scale + g.h.qt.offset : g.h.f[i]; }
    float worst = 0;
    for (uint y = cy * 4; y < (cy + 1) * 4; y++)
        for (uint x = cx * 4; x < (cx + 1) * 4; x++)
        {
            const a = at(y * g.width + x), b = at(y * g.width + x + 1);
            const c = at((y + 1) * g.width + x), d = at((y + 1) * g.width + x + 1);
            float sx = (fabs(d - c) > fabs(b - a) ? fabs(d - c) : fabs(b - a)) * g.cell;
            float sy = (fabs(d - b) > fabs(c - a) ? fabs(d - b) : fabs(c - a)) * g.cell;
            const s = sx * sx + sy * sy;
            if (s > worst) worst = s;
        }
    return worst;
}

void main()
{
    auto g = new Grid; g.width = 64; g.cell = 0.37f;
    auto hf = new float[64 * 64]; foreach (i, ref x; hf) x = (i * 7919 % 101) * 0.25f;
    auto hq = new ushort[64 * 64]; foreach (i, ref x; hq) x = cast(ushort)(i * 104729 % 65536);
    Gen gen; gen.g = g;
    g.h.f = hf;
    foreach (cy; 0 .. 15) foreach (cx; 0 .. 15) assert(worstSlope(gen, cx, cy) == slow(gen, cx, cy));
    g.h.q = hq; g.h.qt = Quant(1.5f, 20.0f);
    foreach (cy; 0 .. 15) foreach (cx; 0 .. 15) assert(worstSlope(gen, cx, cy) == slow(gen, cx, cy));
}
