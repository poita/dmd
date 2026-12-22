/// A* over a grid with a binary heap: structs in arrays, unpredictable branches, neighbour table
import bench;
nothrow @nogc:

enum W = 256, H = 256;
struct Open { uint f; uint idx; }
immutable int[2][8] dirs = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];

struct Heap
{
nothrow @nogc @safe:
    Open[] a; size_t n;
    void push(Open o)
    {
        size_t i = n++;
        while (i > 0)
        {
            const p = (i - 1) / 2;
            if (a[p].f <= o.f) break;
            a[i] = a[p]; i = p;
        }
        a[i] = o;
    }
    Open pop()
    {
        const top = a[0], last = a[--n];
        size_t i = 0;
        for (;;)
        {
            size_t c = 2 * i + 1;
            if (c >= n) break;
            if (c + 1 < n && a[c + 1].f < a[c].f) c++;
            if (last.f <= a[c].f) break;
            a[i] = a[c]; i = c;
        }
        a[i] = last;
        return top;
    }
}

__gshared ubyte[] cost;
__gshared uint[] g;
__gshared Heap heap;

extern(C) void setup()
{
    Rng r;
    cost = array!ubyte(W * H); g = array!uint(W * H); heap.a = array!Open(W * H * 8);
    foreach (ref c; cost) c = r.below(100) < 25 ? 0 : cast(ubyte)(1 + r.below(4));
}

int abs(int x) @safe { return x < 0 ? -x : x; }
int max(int a, int b) @safe { return a > b ? a : b; }

uint search(const ubyte[] cost, uint[] g, ref Heap heap, int sx, int sy, int tx, int ty) @safe
{
    g[] = uint.max;
    heap.n = 0;
    g[sy * W + sx] = 0;
    heap.push(Open(0, sy * W + sx));
    while (heap.n)
    {
        const o = heap.pop();
        const x = cast(int)(o.idx % W), y = cast(int)(o.idx / W);
        const base = g[o.idx];
        if (x == tx && y == ty) return base;
        if (o.f > base + 10 * max(abs(x - tx), abs(y - ty))) continue;
        foreach (k, ref d; dirs)
        {
            const nx = x + d[0], ny = y + d[1];
            if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
            const ni = ny * W + nx;
            if (!cost[ni]) continue;
            const ng = base + (k < 4 ? 10 : 14) * cost[ni];
            if (ng >= g[ni]) continue;
            g[ni] = ng;
            heap.push(Open(ng + 10 * max(abs(nx - tx), abs(ny - ty)), ni));
        }
    }
    return 0;
}

extern(C) ulong kernel()
{
    ulong s;
    foreach (i; 0 .. 4) s = s * 1000003 + search(cost, g, heap, 2 + i, 3, 250 - i * 40, 250);
    return s;
}
