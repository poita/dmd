// Small constant loops left from inside the body, to a block that merges values (a return)
// REQUIRED_ARGS: -O -inline

int firstOver(const(int)[] a, int lim)
{
    foreach (k; 0 .. 4)
        if (a[k] > lim) return k * 10 + a[k];
    return -1;
}

bool around(const(int)[] g, int w, int x, int y, int lim)
{
    foreach (dy; -1 .. 2)
        foreach (dx; -1 .. 2)
        {
            const v = g[(y + dy) * w + x + dx];
            if (v > lim) return false;
            if (v < -lim) return dx < 0;
        }
    return true;
}

float sumUntil(const(float)[] a, float cap)
{
    float s = 0;
    foreach (k; 0 .. 5)
    {
        s += a[k];
        if (s > cap) return s * 2;
    }
    return s;
}

void main()
{
    int[4] a = [1, 5, 9, 2];
    assert(firstOver(a[], 0) == 1);
    assert(firstOver(a[], 4) == 15);
    assert(firstOver(a[], 8) == 29);
    assert(firstOver(a[], 9) == -1);
    int[16] g = [0, 1, 2, 3,  4, 5, 6, 7,  8, 9, -10, 11,  12, 13, 14, 15];
    assert(around(g[], 4, 1, 1, 20));
    assert(!around(g[], 4, 1, 1, 8));
    assert(around(g[], 4, 2, 1, 9) == false);
    assert(around(g[], 4, 1, 2, 9) == false);
    assert(around(g[], 4, 1, 1, 9) == false);
    assert(around(g[], 4, 2, 2, 9) == false);
    float[5] f = [1, 2, 3, 4, 5];
    assert(sumUntil(f[], 100) == 15);
    assert(sumUntil(f[], 5) == 12);
    assert(sumUntil(f[], 0.5f) == 2);
}
