/*
PERMUTE_ARGS: -O -release -inline
DISABLED: win32 linux32 freebsd32
RUN_OUTPUT:
---
4.5 2
2 4.5 6.5
482396 -1.75368e+07
66 326
67 326
67 652
4423000042860000
67 -652 0 1
2.25 1 7
11 22 33
11 13 15 17
1.44779e+06 -5.26059e+07
33.75 15
33.75 15 67.5 30
7.5 6
0 2.5
---
*/
// Aggregates of floats as parameters, results, copies and words (the kernel holds them as a variable per float)
import core.stdc.stdio;
struct V2 { float x = 0, y = 0;
    V2 opBinary(string op)(V2 o) const { return mixin("V2(x " ~ op ~ " o.x, y " ~ op ~ " o.y)"); }
    V2 opBinary(string op)(float s) const { return mixin("V2(x " ~ op ~ " s, y " ~ op ~ " s)"); }
    float dot(V2 o) const { return x * o.x + y * o.y; }
    void opOpAssign(string op)(V2 o) { mixin("x " ~ op ~ "= o.x; y " ~ op ~ "= o.y;"); }
}
struct V3 { float x = 0, y = 0, z = 0;
    V3 opBinary(string op)(V3 o) const { return mixin("V3(x " ~ op ~ " o.x, y " ~ op ~ " o.y, z " ~ op ~ " o.z)"); } }
struct V4 { float x = 0, y = 0, z = 0, w = 0;
    V4 opBinary(string op)(V4 o) const { return mixin("V4(x " ~ op ~ " o.x, y " ~ op ~ " o.y, z " ~ op ~ " o.z, w " ~ op ~ " o.w)"); } }
struct Box { V2 lo, hi; int tag; }
union U { V2 v; ulong bits; }
__gshared V2[8] garr;
__gshared V2 gv;
pragma(inline, false):
V2 mk(float a, float b) { return V2(a, b); }
V2 pass(V2 v) { return v; }
V2 sel(bool c, V2 a, V2 b) { return c ? a : b; }
V2 swapxy(V2 v) { V2 r; r.x = v.y; r.y = v.x; return r; }
float sum(V2 v) { return v.x + v.y; }
V2 loopy(V2 v, int n) { V2 acc = v; foreach (i; 0 .. n) { acc = acc * 1.5f + mk(i, -i); if (acc.x > 100) acc = pass(acc) - V2(50, 50); } return acc; }
V2 fromArr(int i) { return garr[i & 7]; }
void toArr(int i, V2 v) { garr[i & 7] = v; }
void viaPtr(V2* p, V2 v) { *p = v; p.x += 1; }
V2 fromPtr(const(V2)* p) { V2 t = *p; t.y *= 2; return t; }
ulong bitsOf(V2 v) { U u; u.v = v; return u.bits; }
V2 ofBits(ulong b) { U u; u.bits = b; return u.v; }
bool same(V2 a, V2 b) { return a == b; }
Box mkBox(V2 a, V2 b) { Box r; r.lo = a; r.hi = b; r.tag = 7; return r; }
V2 center(ref const Box b) { return (b.lo + b.hi) * 0.5f; }
V3 mk3(float a) { return V3(a, a * 2, a * 3); }
V3 add3(V3 a, V3 b) { return a + b; }
V4 mk4(float a) { return V4(a, a + 1, a + 2, a + 3); }
V4 add4(V4 a, V4 b) { V4 t = a; t = t + b; return t; }
V2 many(V2 a, V2 b, V2 c, V2 d, V2 e) { return a + b * 2 + c * 3 + d * 4 + e * 5; }
V2 mixed(int i, V2 a, long j, float f, V2 b) { return (a + b) * (f + i + j); }
V2 globalRw() { V2 t = gv; gv = t * 2f; return t; }
V2 opass(V2 a, V2 b) { a += b; a += b; return a; }
V2 nested(V2 a) { return pass(swapxy(pass(a + mk(1, 2)))); }
extern(C) int main()
{
    V2 a = mk(1.5f, -2), b = V2(3, 4);
    V2 c = pass(a + b);
    printf("%g %g\n", c.x, c.y);
    c = sel(c.x > 0, swapxy(c), a); printf("%g %g %g\n", c.x, c.y, sum(c));
    c = loopy(c, 37); printf("%g %g\n", c.x, c.y);
    foreach (i; 0 .. 8) toArr(i, mk(i, i * i));
    V2 s; foreach (i; 0 .. 20) s = s + fromArr(i * 3); printf("%g %g\n", s.x, s.y);
    V2 t; viaPtr(&t, s); printf("%g %g\n", t.x, t.y);
    t = fromPtr(&t); printf("%g %g\n", t.x, t.y);
    printf("%llx\n", bitsOf(t)); V2 q = ofBits(bitsOf(t) ^ 0x8000_0000_0000_0000UL); printf("%g %g %d %d\n", q.x, q.y, same(q, t), same(q, q));
    Box bx = mkBox(a, b); V2 ce = center(bx); printf("%g %g %d\n", ce.x, ce.y, bx.tag);
    V3 v3 = add3(mk3(1), mk3(10)); printf("%g %g %g\n", v3.x, v3.y, v3.z);
    V4 v4 = add4(mk4(1), mk4(10)); printf("%g %g %g %g\n", v4.x, v4.y, v4.z, v4.w);
    V2 m = many(a, b, c, s, t); printf("%g %g\n", m.x, m.y);
    m = mixed(3, a, 4, 0.5f, b); printf("%g %g\n", m.x, m.y);
    gv = m; m = globalRw(); printf("%g %g %g %g\n", m.x, m.y, gv.x, gv.y);
    m = opass(a, b); printf("%g %g\n", m.x, m.y);
    m = nested(a); printf("%g %g\n", m.x, m.y);
    return 0;
}
