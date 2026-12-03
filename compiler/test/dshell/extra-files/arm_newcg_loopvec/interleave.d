// Loops storing pairs of adjacent elements, o[2i] and o[2i + 1], done 4 iterations
// at a time with ZIP1/ZIP2 into one store, give what the scalar loop does, also when
// the stores overlap what is loaded.
module interleave;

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

void vecPairBytes(ubyte* o, const(ubyte)* a, const(ubyte)* b, size_t n)
{
    foreach (i; 0 .. n)
    {
        o[i * 2] = a[i];
        o[i * 2 + 1] = cast(ubyte)(b[i] + 1);
    }
}

void vecPairShorts(short* o, const(short)* a, const(short)* b, size_t n)
{
    foreach (i; 0 .. n)
    {
        o[i * 2] = cast(short)(a[i] - b[i]);
        o[i * 2 + 1] = cast(short)(a[i] + b[i]);
    }
}

void vecPairInts(int* o, const(int)* a, size_t n)
{
    foreach (i; 0 .. n)
    {
        o[i * 2] = a[i] * 3;
        o[i * 2 + 1] = a[i] ^ 0x55;
    }
}

void vecPairFloats(float* o, const(float)* a, float s, size_t n)
{
    foreach (i; 0 .. n)
    {
        o[i * 2] = a[i] * s;
        o[i * 2 + 1] = a[i] + s;
    }
}

// a constant trip count and a 32 bit index, as packDetail has: i * 2 fits 32 bits
void vecPairConst(byte* o, const(short)* a, const(ubyte)* b)
{
    foreach (int i; 0 .. 4096)
    {
        int x = a[i] >> 4;
        x = x > 127 ? 127 : (x < -127 ? -127 : x);
        o[i * 2] = cast(byte) x;
        o[i * 2 + 1] = cast(byte)(b[i] >> 1);
    }
}

// the elements every third one apart are not stored by a pair
void novecTriple(ubyte* o, const(ubyte)* a, size_t n)
{
    foreach (i; 0 .. n)
    {
        o[i * 3] = a[i];
        o[i * 3 + 1] = a[i];
    }
}

uint rs = 12345;
uint rnd() { rs = rs * 1103515245 + 12345; return rs >> 8; }

void main()
{
    enum N = 4096 + 7;
    foreach (n; [0, 1, 3, 4, 5, 8, 15, 16, 17, 1000, N])
    {
        auto a = new ubyte[](n), b = new ubyte[](n), o = new ubyte[](2 * n + 8);
        foreach (i; 0 .. n) { a[i] = cast(ubyte) rnd(); b[i] = cast(ubyte) rnd(); }
        vecPairBytes(o.ptr, a.ptr, b.ptr, n);
        foreach (i; 0 .. n)
            check(o[2 * i] == a[i] && o[2 * i + 1] == cast(ubyte)(b[i] + 1));
        foreach (i; 2 * n .. o.length)
            check(o[i] == 0);

        auto sa = new short[](n), sb = new short[](n), so = new short[](2 * n);
        foreach (i; 0 .. n) { sa[i] = cast(short) rnd(); sb[i] = cast(short) rnd(); }
        vecPairShorts(so.ptr, sa.ptr, sb.ptr, n);
        foreach (i; 0 .. n)
            check(so[2 * i] == cast(short)(sa[i] - sb[i]) && so[2 * i + 1] == cast(short)(sa[i] + sb[i]));

        auto ia = new int[](n), io = new int[](2 * n);
        foreach (i; 0 .. n) ia[i] = cast(int) rnd() - 0x400000;
        vecPairInts(io.ptr, ia.ptr, n);
        foreach (i; 0 .. n)
            check(io[2 * i] == ia[i] * 3 && io[2 * i + 1] == (ia[i] ^ 0x55));

        auto fa = new float[](n), fo = new float[](2 * n);
        foreach (i; 0 .. n) fa[i] = cast(int) rnd() * 0.37f;
        vecPairFloats(fo.ptr, fa.ptr, 1.5f, n);
        foreach (i; 0 .. n)
            check(fo[2 * i] == fa[i] * 1.5f && fo[2 * i + 1] == fa[i] + 1.5f);

        // overlapping: the stores run ahead of, or behind, the loads
        foreach (off; [-9, -2, -1, 0, 1, 2, 3, 7, 64])
        {
            auto buf = new ubyte[](3 * n + 200), ref_ = new ubyte[](3 * n + 200);
            foreach (i; 0 .. buf.length) buf[i] = ref_[i] = cast(ubyte) rnd();
            const ao = 100, oo = 100 + off;
            vecPairBytes(buf.ptr + oo, buf.ptr + ao, buf.ptr + ao + n / 2, n);
            foreach (i; 0 .. n)
            {
                check(true);
                const x = ref_[ao + i], y = ref_[ao + n / 2 + i];
                ref_[oo + i * 2] = x;
                ref_[oo + i * 2 + 1] = cast(ubyte)(y + 1);
            }
            check(buf == ref_);
        }

        auto t = new ubyte[](3 * n + 3);
        novecTriple(t.ptr, a.ptr, n);
        foreach (i; 0 .. n)
            check(t[3 * i] == a[i] && t[3 * i + 1] == a[i]);
    }
    auto ca = new short[](4096), cb = new ubyte[](4096), co = new byte[](8192 + 16);
    foreach (i; 0 .. 4096) { ca[i] = cast(short) rnd(); cb[i] = cast(ubyte) rnd(); }
    vecPairConst(co.ptr, ca.ptr, cb.ptr);
    foreach (i; 0 .. 4096)
    {
        int x = ca[i] >> 4;
        x = x > 127 ? 127 : (x < -127 ? -127 : x);
        check(co[2 * i] == x && co[2 * i + 1] == cast(byte)(cb[i] >> 1));
    }
    foreach (i; 8192 .. co.length)
        check(co[i] == 0);
}
