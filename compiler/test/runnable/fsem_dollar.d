// The fast typer (dmd.fsem) must not resolve `$` inside an index to the
// length of an outer array being indexed by the generic path.

struct S
{
    int[] arr;
    float[] fs;
    int last() { return arr[$ - 1]; }
    int lastU() const { return arr[$ - size_t(1)]; }
    float lastF() { return fs[$ - 1] + fs[0]; }
    void setLast(int v) { arr[$ - 1] = v; }
}
int h(int[] a, int[] b)
{
    int s = 0;
    foreach (i; 0 .. b.length)
        s += a[$ - 1] * b[$ - 1 - i];
    return s;
}
int k(int[] a, int[] b)
{
    return b[a[$ - 1]];
}
void main()
{
    S s;
    s.arr = [1, 2, 3];
    s.fs = [1.5f, 2.5f];
    assert(s.last() == 3);
    assert(s.lastU() == 3);
    assert(s.lastF() == 4.0f);
    s.setLast(7);
    assert(s.arr[2] == 7);
    assert(h([1, 2], [3, 4]) == 2 * 4 + 2 * 3);
    assert(k([0, 1], [5, 6, 7]) == 6);
}
