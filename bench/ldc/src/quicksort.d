/// introsort-like quicksort template with a comparison lambda, sorting ints and structs
import bench;
nothrow @nogc:

struct Item { float key; uint id; }

void swap(T)(ref T a, ref T b) @safe { T t = a; a = b; b = t; }

void insertion(alias less, T)(T[] a) @safe
{
    foreach (i; 1 .. a.length)
    {
        T t = a[i];
        size_t j = i;
        while (j > 0 && less(t, a[j - 1])) { a[j] = a[j - 1]; j--; }
        a[j] = t;
    }
}

void qsort(alias less, T)(T[] a) @safe
{
    while (a.length > 16)
    {
        const mid = a.length / 2, last = a.length - 1;
        if (less(a[mid], a[0])) swap(a[mid], a[0]);
        if (less(a[last], a[0])) swap(a[last], a[0]);
        if (less(a[last], a[mid])) swap(a[last], a[mid]);
        T pivot = a[mid];
        size_t i = 0, j = last;
        for (;;)
        {
            while (less(a[i], pivot)) i++;
            while (less(pivot, a[j])) j--;
            if (i >= j) break;
            swap(a[i], a[j]);
            i++; j--;
        }
        if (i < a.length - i) { qsort!less(a[0 .. i]); a = a[i .. $]; }
        else { qsort!less(a[i .. $]); a = a[0 .. i]; }
    }
    insertion!less(a);
}

enum N = 60_000;
__gshared int[] src, tmp;
__gshared Item[] isrc, itmp;

extern(C) void setup()
{
    Rng r;
    src = array!int(N); tmp = array!int(N); isrc = array!Item(N); itmp = array!Item(N);
    foreach (i; 0 .. N) { src[i] = cast(int)r.next(); isrc[i] = Item(cast(float)r.unit(), cast(uint)i); }
}

extern(C) ulong kernel()
{
    tmp[] = src[]; itmp[] = isrc[];
    qsort!((a, b) => a < b)(tmp);
    qsort!((a, b) => a.key < b.key || (a.key == b.key && a.id < b.id))(itmp);
    ulong h;
    foreach (i; 0 .. N) h = h * 31 + tmp[i] + itmp[i].id;
    return h;
}
