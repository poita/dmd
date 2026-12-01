// Loops storing bytes and shorts, done 16 or 8 iterations at a time in lanes of their
// own size, with selects of the values compared as SMAX, SMIN, UMAX and UMIN, give
// what the scalar loop does.
module narrow;

// asserts are compiled out by -release
void check(bool ok, int line = __LINE__)
{
    import core.stdc.stdio : printf;
    import core.stdc.stdlib : abort;
    if (!ok)
    {
        printf("check failed at line %d\n", line);
        abort();
    }
}

// as whiteout lays tread sprites: o = min(max(o, berm), trench)
void vecLayRow(short[] o, const(short)[] berm, const(short)[] trench)
{
    foreach (i; 0 .. o.length)
    {
        short x = o[i];
        const short b = berm[i];
        x = x > b ? x : b;
        const short t = trench[i];
        x = x < t ? x : t;
        o[i] = x;
    }
}

void vecMaxUbyte(ubyte[] o, const(ubyte)[] a)
{
    foreach (i; 0 .. o.length)
    {
        const ubyte x = o[i], y = a[i];
        o[i] = x > y ? x : y;
    }
}

void vecMinByte(byte[] o, const(byte)[] a)
{
    foreach (i; 0 .. o.length)
    {
        const byte x = o[i], y = a[i];
        o[i] = y <= x ? y : x;
    }
}

void vecMinUshort(ushort[] o, const(ushort)[] a)
{
    foreach (i; 0 .. o.length)
    {
        const ushort x = o[i], y = a[i];
        o[i] = x < y ? x : y;
    }
}

void vecClampConst(short[] o)
{
    foreach (i; 0 .. o.length)
    {
        short x = o[i];
        x = x > -100 ? x : -100;
        x = x < 1000 ? x : 1000;
        o[i] = x;
    }
}

void vecClampParam(ubyte[] o, ubyte lo, ubyte hi)
{
    foreach (i; 0 .. o.length)
    {
        ubyte x = o[i];
        x = x > lo ? x : lo;
        x = x < hi ? x : hi;
        o[i] = x;
    }
}

void vecAbsShort(short[] o, const(short)[] a)
{
    foreach (i; 0 .. o.length)
    {
        const short x = a[i];
        o[i] = x < 0 ? cast(short)-x : x;
    }
}

// the sum wraps around in 16 bits before it is compared
void vecWrapMax(short[] o, const(short)[] a, const(short)[] b)
{
    foreach (i; 0 .. o.length)
    {
        const short s = cast(short)(a[i] + b[i]);
        const short y = b[i];
        o[i] = s > y ? s : y;
    }
}

// the sum is compared in 32 bits: not in 16 bit lanes, but in 32 bit ones
void vecWideMax(short[] o, const(short)[] a, const(short)[] b)
{
    foreach (i; 0 .. o.length)
    {
        const int s = a[i] + b[i];
        const int y = b[i];
        o[i] = cast(short)(s > y ? s : y);
    }
}

// a fixed number of iterations over a local copy, not unrolled
void vecBlock(short* row, const(short)* t)
{
    short[32] x = row[0 .. 32];
    foreach (i; 0 .. 32)
    {
        const short tt = t[i];
        x[i] = x[i] < tt ? x[i] : tt;
    }
    row[0 .. 32] = x[];
}

uint seed = 1;
short rnd()
{
    seed = seed * 1103515245 + 12345;
    switch (seed >> 29)
    {
        case 0: return short.max;
        case 1: return short.min;
        case 2: return 0;
        case 3: return -1;
        default: return cast(short)(seed >> 8);
    }
}

int main()
{
    foreach (n; 0 .. 70)
    {
        auto o = new short[n + 1], a = new short[n + 1], b = new short[n + 1], r = new short[n + 1];
        void fill()
        {
            foreach (i; 0 .. n + 1)
            {
                o[i] = rnd();
                a[i] = rnd();
                b[i] = rnd();
            }
            r[] = o[];
        }
        auto ob = cast(ubyte[]) o, ab = cast(ubyte[]) a, rb = cast(ubyte[]) r;

        fill();
        foreach (i; 0 .. n)
            r[i] = cast(short)(r[i] > a[i] ? (r[i] < b[i] ? r[i] : b[i]) : (a[i] < b[i] ? a[i] : b[i]));
        vecLayRow(o[0 .. n], a[0 .. n], b[0 .. n]);
        check(o == r);

        fill();
        foreach (i; 0 .. 2 * n)
            rb[i] = rb[i] > ab[i] ? rb[i] : ab[i];
        vecMaxUbyte(ob[0 .. 2 * n], ab[0 .. 2 * n]);
        check(o == r);

        fill();
        foreach (i; 0 .. 2 * n)
            rb[i] = cast(byte) ab[i] <= cast(byte) rb[i] ? ab[i] : rb[i];
        vecMinByte(cast(byte[]) ob[0 .. 2 * n], cast(byte[]) ab[0 .. 2 * n]);
        check(o == r);

        fill();
        foreach (i; 0 .. n)
            r[i] = cast(ushort) r[i] < cast(ushort) a[i] ? r[i] : a[i];
        vecMinUshort(cast(ushort[]) o[0 .. n], cast(ushort[]) a[0 .. n]);
        check(o == r);

        fill();
        foreach (i; 0 .. n)
            r[i] = r[i] < -100 ? -100 : r[i] > 1000 ? 1000 : r[i];
        vecClampConst(o[0 .. n]);
        check(o == r);

        fill();
        const ubyte lo = cast(ubyte) a[0], hi = cast(ubyte) b[0];
        foreach (i; 0 .. 2 * n)
        {
            ubyte x = rb[i];
            x = x > lo ? x : lo;
            rb[i] = x < hi ? x : hi;
        }
        vecClampParam(ob[0 .. 2 * n], lo, hi);
        check(o == r);

        fill();
        foreach (i; 0 .. n)
            r[i] = cast(short)(a[i] < 0 ? -a[i] : a[i]);
        vecAbsShort(o[0 .. n], a[0 .. n]);
        check(o == r);

        fill();
        foreach (i; 0 .. n)
        {
            const short s = cast(short)(a[i] + b[i]);
            r[i] = s > b[i] ? s : b[i];
        }
        vecWrapMax(o[0 .. n], a[0 .. n], b[0 .. n]);
        check(o == r);

        fill();
        foreach (i; 0 .. n)
        {
            const int s = a[i] + b[i];
            r[i] = cast(short)(s > b[i] ? s : b[i]);
        }
        vecWideMax(o[0 .. n], a[0 .. n], b[0 .. n]);
        check(o == r);
    }
    {
        auto row = new short[40], t = new short[32], r = new short[40];
        foreach (i; 0 .. 40)
            row[i] = rnd();
        foreach (i; 0 .. 32)
            t[i] = rnd();
        r[] = row[];
        foreach (i; 0 .. 32)
            r[3 + i] = r[3 + i] < t[i] ? r[3 + i] : t[i];
        vecBlock(row.ptr + 3, t.ptr);
        check(row == r);
    }
    return 0;
}
