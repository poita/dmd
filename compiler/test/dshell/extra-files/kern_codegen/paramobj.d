// A small aggregate parameter whose address is taken (by its methods, which are
// inlined) is held in registers like a local.

struct Vec2
{
    float x, y;
    Vec2 opBinary(string op)(Vec2 b) const { return Vec2(mixin("x" ~ op ~ "b.x"), mixin("y" ~ op ~ "b.y")); }
    Vec2 opBinary(string op)(float b) const { return Vec2(mixin("x" ~ op ~ "b"), mixin("y" ~ op ~ "b")); }
    float dot(Vec2 b) const { return x * b.x + y * b.y; }
}

// o and side are read in the loop: from registers, not from their stack copies
float loop15_walk(const(ubyte)* cells, Vec2 o, Vec2 side, float room, float step)
{
    float d = 0;
    while (d < room && cells[cast(uint)(o + side * d).dot(Vec2(2, 64))])
        d += step;
    return d;
}

float no0_str_sum(Vec2 a, Vec2 b)
{
    return (a + b).dot(a - b);
}

void main()
{
    ubyte[4096] c;
    c[0 .. 200] = 1;     // the walk reads cell 2 * (2 + d)
    assert(loop15_walk(c.ptr, Vec2(2, 0), Vec2(1, 0), 1000, 1) == 98);
    assert(loop15_walk(c.ptr, Vec2(2, 0), Vec2(1, 0), 50, 1) == 50);
    assert(no0_str_sum(Vec2(3, 4), Vec2(1, 2)) == 4 * 2 + 6 * 2);
}
