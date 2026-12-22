/// UTF-8 decoding to code points and re-encoding
import bench;
nothrow @nogc:
__gshared char[] text, outp;
size_t encode(char[] d, size_t o, dchar c) @safe
{
    if (c < 0x80) { d[o++] = cast(char)c; return o; }
    if (c < 0x800) { d[o++] = cast(char)(0xC0 | c >> 6); d[o++] = cast(char)(0x80 | c & 0x3F); return o; }
    if (c < 0x10000) { d[o++] = cast(char)(0xE0 | c >> 12); d[o++] = cast(char)(0x80 | c >> 6 & 0x3F); d[o++] = cast(char)(0x80 | c & 0x3F); return o; }
    d[o++] = cast(char)(0xF0 | c >> 18); d[o++] = cast(char)(0x80 | c >> 12 & 0x3F); d[o++] = cast(char)(0x80 | c >> 6 & 0x3F); d[o++] = cast(char)(0x80 | c & 0x3F);
    return o;
}
dchar decode(const char[] s, ref size_t i) @safe
{
    const c = s[i];
    if (c < 0x80) { i++; return c; }
    const n = c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
    if (i + n > s.length) { i = s.length; return 0xFFFD; }
    uint r = c & (0x7F >> n);
    foreach (k; 1 .. n) { const x = s[i + k]; if ((x & 0xC0) != 0x80) { i += k; return 0xFFFD; } r = r << 6 | (x & 0x3F); }
    i += n;
    return cast(dchar)r;
}
extern(C) void setup()
{
    Rng r; text = array!char(1 << 19); outp = array!char((1 << 19) + 8);
    size_t n;
    while (n + 4 < text.length)
    {
        const k = r.below(100);
        n = encode(text, n, k < 70 ? 32 + r.below(90) : k < 85 ? 0xA0 + r.below(0x700) : k < 97 ? 0x1000 + r.below(0xC000) : 0x10000 + r.below(0x10000));
    }
    text = text[0 .. n];
}
extern(C) ulong kernel()
{
    size_t i, o; ulong h;
    auto t = text; auto d = outp;
    while (i < t.length) { const c = decode(t, i); h = h * 31 + c; o = encode(d, o, c >= 'a' && c <= 'z' ? cast(dchar)(c - 32) : c); }
    foreach (x; d[0 .. o]) h = h * 33 + x;
    return h;
}
