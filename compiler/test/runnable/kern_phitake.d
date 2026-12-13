// A float on its way into a loop phi takes over the phi's register; the phi must not then be spilled
// and its register given to another value (AArch64: Vec2 held as two floats)
// REQUIRED_ARGS: -O -release -inline
// DISABLED: win32 linux32 freebsd32
struct Vec2 { float x, y; Vec2 opBinary(string op)(Vec2 o) const { return mixin("Vec2(x " ~ op ~ " o.x, y " ~ op ~ " o.y)"); } Vec2 opBinary(string op)(float s) const { return mixin("Vec2(x " ~ op ~ " s, y " ~ op ~ " s)"); } }
struct Vec3 { float x, y, z; }
struct World { int[64] occ; float tx, ty; int n; }
pragma(inline, false) Vec3 boxExtentsOf(int k) { return Vec3(1.0f + k * 0.01f, 2.0f, 0.5f); }
pragma(inline, false) float groundUnder(ref World w, Vec2 p) { return p.x * 0.01f + p.y * 0.02f; }
pragma(inline, false) bool wreckCovers(ref World w, Vec2 lo, Vec2 hi) { return lo.x < -100 || hi.y > 1000; }
pragma(inline, false) Vec2 scrap(ref World w, bool strict)
{
    float best = float.max;
    Vec2 c = Vec2(-1, -1);
    bool found = false;
    const target = Vec2(w.tx, w.ty);
    foreach (r; -4 .. 5)
        foreach (q; -4 .. 5)
        {
            if (w.occ[(r + 4) * 7 + (q + 4) % 7] == 1) continue;
            const h = Vec2((q + r * 0.5f) * 40.0f, r * 34.641f);
            const dd = h - target;
            const d2 = dd.x * dd.x + dd.y * dd.y;
            if (w.n > 100 && strict) continue;
            if (!(d2 < best)) continue;
            const e = boxExtentsOf(r + q);
            const hh = Vec2(e.x, e.y) * 0.5f;
            if (h.x - hh.x < -200 || h.x + hh.x > 200) continue;
            if (h.y - hh.y < -200 || h.y + hh.y > 200) continue;
            if (groundUnder(w, h) > 5) continue;
            if (wreckCovers(w, h - hh, h + hh)) continue;
            best = d2; c = h; found = true;
        }
    assert(found);
    return c + Vec2(0.25f, 0.5f);
}
void main()
{
    static immutable float[2][4] expect = [[0x1.44p+4f, 0x1.1920c4p+5f],[0x1.42p+5f, 0x1p-1f],[0x1.e2p+5f, -0x1.1120c4p+5f],[0x1.41p+6f, -0x1.1320c4p+6f]];
    World w; foreach (i, ref o; w.occ) o = cast(int)(i % 5 == 0); w.tx = 30; w.ty = 50; w.n = 3;
    foreach (t; 0 .. 4)
    {
        w.tx = 30 + t * 17; w.ty = 50 - t * 40;
        const v = scrap(w, (t & 1) != 0);
        assert(v.x == expect[t][0] && v.y == expect[t][1]);
    }
}
