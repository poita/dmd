// Float aggregates returned in registers, clamps and conditional products as selects
struct PW { float a = 0, b = 0, c = 0, d = 0; }
struct M { float lo, hi, k; }

PW paintAt(ref const M m, float h)
{
    PW w;
    float t = (h - m.lo) / (m.hi - m.lo);
    t = t < 0 ? 0 : (t > 1 ? 1 : t);
    w.a = 1 - t;
    if (h > m.k) w.b = t * m.k;
    w.c = t * t;
    return w;
}

struct V2 { double x, y; }
V2 mk(double a, int s) { V2 v; v.x = a; if (s) v.y = a * 2; else v.y = -a; v.x += 1; return v; }

struct V3 { float x, y, z; }
V3 cross(V3 a, V3 b) { V3 r; r.x = a.y*b.z - a.z*b.y; r.y = a.z*b.x - a.x*b.z; r.z = a.x*b.y - a.y*b.x; return r; }

void main()
{
    const M m = M(0.25f, 0.75f, 0.5f);
    auto w = paintAt(m, 0.0f);
    assert(w.a == 1 && w.b == 0 && w.c == 0 && w.d == 0);
    w = paintAt(m, 1.0f);
    assert(w.a == 0 && w.b == 0.5f && w.c == 1 && w.d == 0);
    w = paintAt(m, 0.5f);
    assert(w.a == 0.5f && w.b == 0 && w.c == 0.25f && w.d == 0);
    w = paintAt(m, 0.625f);
    assert(w.a == 0.25f && w.b == 0.375f && w.c == 0.5625f);
    auto v = mk(1.5, 1); assert(v.x == 2.5 && v.y == 3);
    v = mk(1.5, 0); assert(v.x == 2.5 && v.y == -1.5);
    auto c = cross(V3(1, 2, 3), V3(4, 5, 7));
    assert(c.x == -1 && c.y == 5 && c.z == -3);
}
