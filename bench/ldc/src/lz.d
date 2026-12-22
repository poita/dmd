/// LZ77 style byte compressor and decompressor: hash table, match extension, byte copies
import bench;
nothrow @nogc:

enum N = 256 * 1024;
__gshared ubyte[] src, comp, back;
__gshared uint[] table;

extern(C) void setup()
{
    Rng r;
    src = array!ubyte(N); comp = array!ubyte(N * 2); back = array!ubyte(N); table = array!uint(1 << 14);
    size_t i;
    while (i < N)
    {
        if (i > 1000 && r.below(3))
        {
            const from = i - 1 - r.below(900), len = 4 + r.below(40);
            foreach (k; 0 .. len) if (i < N) { src[i] = src[from + k]; i++; }
        }
        else foreach (k; 0 .. 1 + r.below(12)) if (i < N) src[i++] = cast(ubyte)('a' + r.below(26));
    }
}

uint read32(const ubyte[] s, size_t i) @trusted { return *cast(const uint*)&s[i]; }

size_t compress(const ubyte[] s, ubyte[] d, uint[] table) @safe
{
    table[] = 0;
    size_t i, o, lit;
    void literals(size_t end)
    {
        while (lit < end)
        {
            const n = end - lit > 127 ? 127 : end - lit;
            d[o++] = cast(ubyte)n;
            foreach (k; 0 .. n) d[o++] = s[lit + k];
            lit += n;
        }
    }
    while (i + 8 < s.length)
    {
        const v = read32(s, i);
        const h = (v * 2654435761u) >> 18;
        const cand = table[h];
        table[h] = cast(uint)i;
        if (cand < i && i - cand < 65536 && read32(s, cand) == v)
        {
            literals(i);
            size_t len = 4;
            while (i + len < s.length && len < 130 && s[cand + len] == s[i + len]) len++;
            const dist = i - cand;
            d[o++] = cast(ubyte)(0x80 | (len - 4));
            d[o++] = cast(ubyte)dist; d[o++] = cast(ubyte)(dist >> 8);
            i += len; lit = i;
        }
        else i++;
    }
    literals(s.length);
    return o;
}

size_t expand(const ubyte[] s, ubyte[] d) @safe
{
    size_t i, o;
    while (i < s.length)
    {
        const c = s[i++];
        if (c & 0x80)
        {
            const len = (c & 0x7F) + 4, dist = s[i] | s[i + 1] << 8;
            i += 2;
            foreach (k; 0 .. len) { d[o] = d[o - dist]; o++; }
        }
        else { foreach (k; 0 .. c) d[o + k] = s[i + k]; o += c; i += c; }
    }
    return o;
}

extern(C) ulong kernel()
{
    const n = compress(src, comp, table);
    const m = expand(comp[0 .. n], back);
    ulong h = n * 1000003 + m;
    foreach (i; 0 .. N) h += back[i] == src[i];
    return h;
}
