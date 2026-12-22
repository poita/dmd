/// small ray tracer: Vec3 structs passed and returned by value, operator overloads, recursion
import bench;
import core.math : sqrt;
nothrow @nogc:

struct Vec3
{
nothrow @nogc @safe:
    float x = 0, y = 0, z = 0;
    Vec3 opBinary(string op)(Vec3 o) const { return Vec3(mixin("x" ~ op ~ "o.x"), mixin("y" ~ op ~ "o.y"), mixin("z" ~ op ~ "o.z")); }
    Vec3 opBinary(string op : "*")(float s) const { return Vec3(x * s, y * s, z * s); }
    Vec3 opUnary(string op : "-")() const { return Vec3(-x, -y, -z); }
}
float dot(Vec3 a, Vec3 b) @safe { return a.x * b.x + a.y * b.y + a.z * b.z; }
Vec3 normalize(Vec3 a) @safe { return a * (1 / sqrt(dot(a, a))); }

struct Ray { Vec3 o, d; }
struct Sphere { Vec3 c; float r = 0; Vec3 colour; float mirror = 0; }

__gshared Sphere[24] scene;

extern(C) void setup()
{
    Rng r;
    foreach (ref s; scene)
        s = Sphere(Vec3(cast(float)(r.unit() * 10 - 5), cast(float)(r.unit() * 6 - 3), cast(float)(r.unit() * 8 + 4)), cast(float)(r.unit() + 0.3),
                   Vec3(cast(float)r.unit(), cast(float)r.unit(), cast(float)r.unit()), cast(float)(r.unit() * 0.5));
}

bool hit(ref const Sphere s, ref const Ray r, ref float t) @safe
{
    const oc = r.o - s.c;
    const b = dot(oc, r.d), c = dot(oc, oc) - s.r * s.r;
    const disc = b * b - c;
    if (disc < 0) return false;
    const q = sqrt(disc);
    float x = -b - q;
    if (x < 1e-3f) x = -b + q;
    if (x < 1e-3f || x >= t) return false;
    t = x;
    return true;
}

Vec3 trace(Ray r, int depth, const Sphere[] scene) @safe
{
    float t = float.max;
    size_t best = size_t.max;
    foreach (i, ref s; scene) if (hit(s, r, t)) best = i;
    if (best == size_t.max) { const k = 0.5f * (r.d.y + 1); return Vec3(1, 1, 1) * (1 - k) + Vec3(0.5f, 0.7f, 1) * k; }
    const s = &scene[best];
    const p = r.o + r.d * t;
    const n = normalize(p - s.c);
    const light = normalize(Vec3(1, 2, -1.5f));
    float shade = dot(n, light);
    if (shade < 0) shade = 0;
    float st = float.max;
    const sray = Ray(p, light);
    foreach (ref o; scene) if (hit(o, sray, st)) { shade *= 0.3f; break; }
    Vec3 c = s.colour * (0.2f + 0.8f * shade);
    if (depth > 0 && s.mirror > 0) c = c * (1 - s.mirror) + trace(Ray(p, r.d - n * (2 * dot(n, r.d))), depth - 1, scene) * s.mirror;
    return c;
}

extern(C) ulong kernel()
{
    ulong h;
    foreach (y; 0 .. 120) foreach (x; 0 .. 160)
    {
        const c = trace(Ray(Vec3(0, 0, -4), normalize(Vec3((x - 80) / 80.0f, (60 - y) / 80.0f, 1.2f))), 3, scene[]);
        h = h * 31 + cast(uint)(c.x * 255) + (cast(uint)(c.y * 255) << 8) + (cast(uint)(c.z * 255) << 16);
    }
    return h;
}
