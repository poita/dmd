// Clamps in 32 bit lanes, q > C ? C : (q < D ? D : q), done with SMAX/SMIN (or
// UMAX/UMIN) where that is what they are, give what the scalar loop does, also
// when D > C, where they are not a minimum of a maximum.
module clamp32;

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

void vecSnorm(int* o, const(float)* a, size_t n)
{
    foreach (i; 0 .. n)
    {
        int q = cast(int)(a[i] * 127 + (a[i] >= 0 ? 0.5f : -0.5f));
        q = q > 127 ? 127 : (q < -127 ? -127 : q);
        o[i] = q;
    }
}

int sClamp(int q, int c, int d) { return q > c ? c : (q < d ? d : q); }

void vecClampInverted(int* o, const(int)* a, size_t n)
{
    foreach (i; 0 .. n)
    {
        const q = a[i];
        o[i] = q > 10 ? 10 : (q < 20 ? 20 : q);     // D > C: not min(max(q, 20), 10)
    }
}

void vecClampLow(int* o, const(int)* a, size_t n)
{
    foreach (i; 0 .. n)
    {
        const q = a[i];
        o[i] = q < -5 ? -5 : (q > 100 ? 100 : q);   // max(min(q, 100), -5)
    }
}

void vecClampUnsigned(uint* o, const(uint)* a, size_t n)
{
    foreach (i; 0 .. n)
    {
        const q = a[i];
        o[i] = q > 1000 ? 1000 : (q < 7 ? 7 : q);
    }
}

void vecClampEqual(int* o, const(int)* a, size_t n)
{
    foreach (i; 0 .. n)
    {
        const q = a[i];
        o[i] = q >= 3 ? 3 : (q <= 3 ? 3 : q);
    }
}

uint rs = 777;
uint rnd() { rs = rs * 1103515245 + 12345; return rs; }

void main()
{
    foreach (n; [0, 1, 3, 4, 5, 17, 1000])
    {
        auto f = new float[](n);
        auto a = new int[](n), o = new int[](n);
        foreach (i; 0 .. n)
        {
            final switch (i % 4)
            {
                case 0: f[i] = cast(int)(rnd() % 2000) / 1000.0f - 1; break;
                case 1: f[i] = cast(int) rnd() * 1e-6f; break;
                case 2: f[i] = (i & 8) ? float.nan : -float.infinity; break;
                case 3: f[i] = (i & 8) ? -0.0f : float.infinity; break;
            }
            a[i] = (i & 1) ? cast(int)(rnd() % 300) - 150 : cast(int) rnd();
        }
        vecSnorm(o.ptr, f.ptr, n);
        foreach (i; 0 .. n)
        {
            int q = cast(int)(f[i] * 127 + (f[i] >= 0 ? 0.5f : -0.5f));
            check(o[i] == sClamp(q, 127, -127));
        }
        vecClampInverted(o.ptr, a.ptr, n);
        foreach (i; 0 .. n)
            check(o[i] == sClamp(a[i], 10, 20));
        vecClampLow(o.ptr, a.ptr, n);
        foreach (i; 0 .. n)
            check(o[i] == (a[i] < -5 ? -5 : (a[i] > 100 ? 100 : a[i])));
        auto u = cast(uint[]) a, uo = new uint[](n);
        vecClampUnsigned(uo.ptr, u.ptr, n);
        foreach (i; 0 .. n)
            check(uo[i] == (u[i] > 1000 ? 1000 : (u[i] < 7 ? 7 : u[i])));
        vecClampEqual(o.ptr, a.ptr, n);
        foreach (i; 0 .. n)
            check(o[i] == 3);
    }
}
