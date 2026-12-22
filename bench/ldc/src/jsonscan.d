/// JSON validating scanner: byte loops, switches, recursion, number parsing
import bench;
import core.stdc.stdio : snprintf;
nothrow @nogc:

struct Parser
{
nothrow @nogc @safe:
    const(char)[] s; size_t i; ulong sum; bool bad;

    void ws() { while (i < s.length && (s[i] == ' ' || s[i] == '\n' || s[i] == '\t' || s[i] == '\r')) i++; }
    void str()
    {
        i++;
        uint h;
        while (i < s.length && s[i] != '"')
        {
            if (s[i] == '\\') i++;
            h = h * 31 + s[i];
            i++;
        }
        i++;
        sum += h;
    }
    void num()
    {
        bool neg;
        if (s[i] == '-') { neg = true; i++; }
        long v; double f = 0, scale = 1;
        while (i < s.length && s[i] >= '0' && s[i] <= '9') v = v * 10 + (s[i++] - '0');
        if (i < s.length && s[i] == '.')
        {
            i++;
            while (i < s.length && s[i] >= '0' && s[i] <= '9') { f = f * 10 + (s[i++] - '0'); scale *= 10; }
        }
        const r = v + f / scale;
        sum += cast(long)((neg ? -r : r) * 1000);
    }
    void value()
    {
        ws();
        if (i >= s.length) { bad = true; return; }
        switch (s[i])
        {
            case '{':
                i++; ws();
                if (s[i] == '}') { i++; return; }
                for (;;)
                {
                    ws(); str(); ws();
                    if (s[i] != ':') { bad = true; return; }
                    i++; value(); ws();
                    if (s[i] == ',') { i++; continue; }
                    if (s[i] != '}') bad = true;
                    i++; return;
                }
            case '[':
                i++; ws();
                if (s[i] == ']') { i++; return; }
                for (;;)
                {
                    value(); ws();
                    if (s[i] == ',') { i++; continue; }
                    if (s[i] != ']') bad = true;
                    i++; return;
                }
            case '"': str(); return;
            case 't': i += 4; sum += 3; return;
            case 'f': i += 5; sum += 5; return;
            case 'n': i += 4; sum += 7; return;
            case '-': case '0': .. case '9': num(); return;
            default: bad = true; i = s.length; return;
        }
    }
}

__gshared char[] text;
extern(C) void setup()
{
    Rng r;
    text = array!char(400_000);
    size_t n;
    void put(const(char)* f, int a, int b) { n += snprintf(text.ptr + n, text.length - n, f, a, b); }
    put("[", 0, 0);
    while (n < 380_000)
    {
        put("{\"id\": %d, \"pos\": [%d.25, ", r.below(1_000_000), r.below(1000));
        put("-%d.%d], ", r.below(500), r.below(1000));
        put("\"name\": \"unit \\\"%d\\\" of squad %d\", \"alive\": true, \"target\": null, \"tags\": []},\n  ", r.below(99), r.below(99));
    }
    put("%d]", 1, 0);
    text = text[0 .. n];
}

extern(C) ulong kernel()
{
    ulong h;
    foreach (k; 0 .. 4) { auto p = Parser(text); p.value(); h = h * 7 + p.sum + p.bad; }
    return h;
}
