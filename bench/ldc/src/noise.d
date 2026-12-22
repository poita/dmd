/// fractal gradient noise on floats: floor, lattice hash, lerp (game terrain)
import bench;
import core.math : fabs;
nothrow @nogc:

struct Vec2 { float x, y; Vec2 opBinary(string op)(Vec2 o) const { return Vec2(mixin("x" ~ op ~ "o.x"), mixin("y" ~ op ~ "o.y")); } }

int ifloor(float x) @safe { const i = cast(int)x; return i > x ? i - 1 : i; }
uint hash(int x, int y, uint seed) @safe
{
    uint h = seed ^ (x * 0x27d4eb2d) ^ (y * 0x165667b1);
    h ^= h >> 15; h *= 0x85ebca6b; h ^= h >> 13;
    return h;
}
float grad(uint h, float x, float y) @safe
{
    final switch (h & 7)
    {
        case 0: return x + y;
        case 1: return x - y;
        case 2: return -x + y;
        case 3: return -x - y;
        case 4: return x;
        case 5: return -x;
        case 6: return y;
        case 7: return -y;
    }
}
float fade(float t) @safe { return t * t * t * (t * (t * 6 - 15) + 10); }
float lerp(float a, float b, float t) @safe { return a + (b - a) * t; }

float noise(Vec2 p, uint seed) @safe
{
    const ix = ifloor(p.x), iy = ifloor(p.y);
    const fx = p.x - ix, fy = p.y - iy;
    const u = fade(fx), v = fade(fy);
    return lerp(lerp(grad(hash(ix, iy, seed), fx, fy), grad(hash(ix + 1, iy, seed), fx - 1, fy), u),
                lerp(grad(hash(ix, iy + 1, seed), fx, fy - 1), grad(hash(ix + 1, iy + 1, seed), fx - 1, fy - 1), u), v);
}
float fbm(Vec2 p, int octaves, uint seed) @safe
{
    float sum = 0, amp = 0.5f;
    foreach (o; 0 .. octaves) { sum += amp * noise(p, seed + o); p = Vec2(p.x * 2, p.y * 2); amp *= 0.5f; }
    return sum;
}

extern(C) void setup() {}
extern(C) ulong kernel()
{
    ulong h;
    foreach (y; 0 .. 128) foreach (x; 0 .. 128)
        h = h * 31 + bits(fbm(Vec2(x * 0.037f - 3, y * 0.041f - 2), 6, 1234));
    return h;
}
