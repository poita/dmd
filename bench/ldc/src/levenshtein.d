/// edit distance: integer dynamic programming with min of three
import bench;
nothrow @nogc:
enum N = 1200;
__gshared ubyte[] a, b; __gshared int[] row;
extern(C) void setup()
{
    Rng r; a = array!ubyte(N); b = array!ubyte(N); row = array!int(N + 1);
    foreach (i; 0 .. N) { a[i] = cast(ubyte)r.below(4); b[i] = r.below(3) ? a[i] : cast(ubyte)r.below(4); }
}
T min(T)(T a, T b) @safe { return a < b ? a : b; }
int distance(const ubyte[] a, const ubyte[] b, int[] row) @safe
{
    foreach (j; 0 .. b.length + 1) row[j] = cast(int)j;
    foreach (i; 0 .. a.length)
    {
        int diag = row[0];
        row[0] = cast(int)i + 1;
        foreach (j; 0 .. b.length)
        {
            const up = row[j + 1];
            row[j + 1] = min(min(up, row[j]) + 1, diag + (a[i] != b[j]));
            diag = up;
        }
    }
    return row[b.length];
}
extern(C) ulong kernel() { return distance(a, b, row); }
