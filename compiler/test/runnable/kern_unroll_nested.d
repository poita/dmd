// Full unrolling of an inner constant-trip loop whose result reaches the outer loop's phi
// through the block after its exit (kernel backend).
void drv(const(ubyte)[] g, ubyte[] o, int w, int h)
{
    foreach (y; 0 .. h)
        foreach (x; 0 .. w)
        {
            uint acc = 0;
            foreach (dy; -1 .. 1)
                foreach (dx; -1 .. 1)
                {
                    const yy = y + dy, xx = x + dx;
                    if (yy < 0 || xx < 0 || yy >= h || xx >= w) continue;
                    acc |= g[yy * w + xx] & 1;
                }
            o[y * w + x] = cast(ubyte)(acc | g[y * w + x]);
        }
}

int sums(int n)
{
    int total = 0;
    foreach (i; 0 .. n)
    {
        int s = i;
        foreach (k; 0 .. 3)
            s = s * 2 + k;
        total += s;
    }
    return total;
}

void main()
{
    enum W = 7, H = 5;
    ubyte[W * H] g, o;
    uint s = 12345;
    foreach (ref b; g) { s = s * 1103515245 + 12345; b = cast(ubyte)(s >> 16); }
    drv(g[], o[], W, H);
    foreach (y; 0 .. H)
        foreach (x; 0 .. W)
        {
            uint acc = 0;
            foreach (yy; y - 1 .. y + 1)
                foreach (xx; x - 1 .. x + 1)
                    if (yy >= 0 && xx >= 0 && yy < H && xx < W) acc |= g[yy * W + xx] & 1;
            assert(o[y * W + x] == cast(ubyte)(acc | g[y * W + x]));
        }
    int t = 0;
    foreach (i; 0 .. 10) t += i * 8 + 4;
    assert(sums(10) == t);
}
