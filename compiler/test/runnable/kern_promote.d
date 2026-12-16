// Locals reached through `this` or `ref` by functions inlined in the backend, copied a word at a time
// (DMD_KERN: promoteFrameObjects in kern/lower.d)
// REQUIRED_ARGS: -O -inline -release

struct V3 { float x, y, z;
    V3 opBinary(string op)(V3 o) const { return mixin("V3(x " ~ op ~ " o.x, y " ~ op ~ " o.y, z " ~ op ~ " o.z)"); }
    V3 opBinary(string op)(float s) const { return mixin("V3(x " ~ op ~ " s, y " ~ op ~ " s, z " ~ op ~ " s)"); }
    float dot(V3 o) const { return x * o.x + y * o.y + z * o.z; }
    void scale(float s) { x *= s; y *= s; z *= s; }
}
struct U { V3 pos, vel; int id; }

float f(ref U u, ref U o)
{
    const d = o.pos - u.pos;
    const l2 = d.dot(d);
    V3 acc = d * (1.0f / (l2 + 1.0f));
    return acc.x + acc.y + acc.z;
}

void step(U[] us, float dt)
{
    foreach (ref u; us)
    {
        V3 acc = V3(0, -9.8f, 0);
        foreach (ref o; us)
        {
            if (o.id == u.id) continue;
            const d = o.pos - u.pos;
            const l2 = d.dot(d);
            if (l2 < 25.0f) acc = acc + d * (1.0f / (l2 + 1.0f));
        }
        u.vel = u.vel + acc * dt;
        u.pos = u.pos + u.vel * dt;
    }
}

struct Small { ubyte a; short b; int c; long d;
    void bump(int k) { a += cast(ubyte)k; b -= cast(short)k; c ^= k; d += a; }
    int sum() const { return a + b + c + cast(int)d; }
}

int narrow(int n)
{
    Small s = Small(250, -3, 7, 1);
    foreach (i; 0 .. n) s.bump(i);
    Small t = s;        // a copy
    t.bump(3);
    return s.sum() * 3 + t.sum();
}

struct Pair { int a, b; void swap() { const t = a; a = b; b = t; } }

int swaps(int n)
{
    Pair p = Pair(1, 2), q;
    foreach (i; 0 .. n) { p.swap(); q = p; q.a += i; p.b += q.a & 1; }
    return p.a * 1000 + p.b * 10 + q.a;
}

V3 viaRef(ref V3 v) { v.scale(2); return v; }

void main()
{
    U[3] us = [U(V3(0, 1, 2), V3(0, 0, 0), 0), U(V3(1, 1, 1), V3(1, 0, 0), 1), U(V3(-1, 2, 0), V3(0, 1, 0), 2)];
    const r = f(us[0], us[1]);
    assert(r > 0.34f && r < 0.35f);     // d = (1, 0, -1), l2 = 2, acc = d / 3
    foreach (i; 0 .. 10) step(us[], 0.01f);
    assert(us[0].pos.y < 1.0f && us[2].vel.y < 1.0f);
    float chk = 0;
    foreach (ref u; us) chk += u.pos.x + u.pos.y * 2 + u.pos.z * 3;
    assert(chk > 7.6f && chk < 7.9f);

    // reference values computed without inlining
    static int narrowRef(int n)
    {
        int a = 250, b = -3, c = 7; long d = 1;
        void bump(int k) { a = cast(ubyte)(a + k); b = cast(short)(b - k); c ^= k; d += a; }
        foreach (i; 0 .. n) bump(i);
        const sa = a, sb = b, sc = c; const sd = d;
        bump(3);
        return (sa + sb + sc + cast(int)sd) * 3 + (a + b + c + cast(int)d);
    }
    foreach (n; [0, 1, 5, 17, 300])
        assert(narrow(n) == narrowRef(n));
    assert(swaps(0) == 1020);
    assert(swaps(7) == swaps(7));
    {
        int a = 1, b = 2, qa = 0;
        foreach (i; 0 .. 7) { const t = a; a = b; b = t; qa = a + i; b += qa & 1; }
        assert(swaps(7) == a * 1000 + b * 10 + qa);
    }
    V3 v = V3(1, 2, 3);
    const w = viaRef(v);
    assert(v.x == 2 && w.z == 6);
}
