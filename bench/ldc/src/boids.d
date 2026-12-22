/// array-of-structs unit simulation: neighbour separation, steering, clamping
import bench;
import core.math : sqrt;
nothrow @nogc:

struct V2
{
nothrow @nogc @safe:
    float x = 0, y = 0;
    V2 opBinary(string op)(V2 o) const if (op != "*") { return V2(mixin("x" ~ op ~ "o.x"), mixin("y" ~ op ~ "o.y")); }
    V2 opBinary(string op : "*")(float s) const { return V2(x * s, y * s); }
    void opOpAssign(string op)(V2 o) { mixin("x" ~ op ~ "=o.x;"); mixin("y" ~ op ~ "=o.y;"); }
    float len2() const { return x * x + y * y; }
}
struct Unit { V2 pos, vel, goal; float radius = 0; int team; bool alive; float hp = 0; }

enum N = 300;
__gshared Unit[] units, start;

extern(C) void setup()
{
    Rng r;
    units = array!Unit(N); start = array!Unit(N);
    float f(float s) { return cast(float)(r.unit() * s); }
    foreach (i, ref u; start) u = Unit(V2(f(100), f(100)), V2(0, 0), V2(f(100), f(100)), 0.5f + f(1), cast(int)(i & 1), i % 17 != 0, 100);
}

float clamp(float x, float lo, float hi) @safe { return x < lo ? lo : x > hi ? hi : x; }

void tick(Unit[] units, float dt) @safe
{
    foreach (i, ref u; units)
    {
        if (!u.alive) continue;
        V2 push;
        foreach (j, ref o; units)
        {
            if (i == j || !o.alive) continue;
            const d = u.pos - o.pos;
            const r = u.radius + o.radius;
            const l2 = d.len2();
            if (l2 >= r * r || l2 == 0) continue;
            const l = sqrt(l2);
            push += d * ((r - l) / l);
            if (u.team != o.team) u.hp -= 0.1f;
        }
        V2 want = u.goal - u.pos;
        const w2 = want.len2();
        if (w2 > 1) want = want * (1 / sqrt(w2));
        u.vel = u.vel * 0.9f + (want + push * 2) * 0.5f;
        u.vel.x = clamp(u.vel.x, -3, 3); u.vel.y = clamp(u.vel.y, -3, 3);
    }
    foreach (ref u; units)
    {
        if (!u.alive) continue;
        u.pos += u.vel * dt;
        u.pos.x = clamp(u.pos.x, 0, 100); u.pos.y = clamp(u.pos.y, 0, 100);
        if (u.hp <= 0) u.alive = false;
    }
}

extern(C) ulong kernel()
{
    units[] = start[];
    foreach (t; 0 .. 40) tick(units, 0.1f);
    ulong h;
    foreach (ref u; units) h = h * 31 + bits(u.pos.x) + bits(u.pos.y) + bits(u.hp);
    return h;
}
