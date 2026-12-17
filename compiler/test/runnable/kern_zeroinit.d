/* REQUIRED_ARGS: -O -release -inline
 * Direct lowering: `T x;` of an all-zero struct is initialised from the integer 0 and must clear the whole struct.
 */
struct A { uint a; }
struct B { float f = 0; }
struct C { ulong a, b; }
struct D3 { uint a, b, c; }
struct E { uint a; ulong b; uint c; ubyte d; ulong e, f, g, h, i; }
static assert(E.sizeof >= 60);

__gshared ubyte[256] seen;
__gshared size_t nseen;
void keep(void* p, size_t n) { foreach (i; 0 .. n) seen[nseen++] = (cast(ubyte*)p)[i]; }
void kA(ref A t) { keep(&t, t.sizeof); }
void kB(ref B t) { keep(&t, t.sizeof); }
void kC(ref C t) { keep(&t, t.sizeof); }
void kD(ref D3 t) { keep(&t, t.sizeof); }
void kE(ref E t) { keep(&t, t.sizeof); }

void dirty()
{
    ulong[128] junk = 0xdeadbeefdeadbeef;
    foreach (ref j; junk) j = j * 3 + 1;
    keep(junk.ptr, 8);
    nseen = 0;
}

void f(uint x)
{
    A a; B b; C c; D3 d; E e;
    a.a |= x; b.f += 1; c.b += x; d.c ^= x; e.c += x; e.g ^= x;
    kA(a); kB(b); kC(c); kD(d); kE(e);
}

void main()
{
    dirty();
    f(5);
    assert(nseen == 4 + 4 + 16 + 12 + E.sizeof);
    size_t nonzero;
    foreach (i; 0 .. nseen) if (seen[i]) ++nonzero;
    // a.a = 5, b.f = 1.0f (2 bytes 0x80 0x3f), c.b = 5, d.c = 5, e.c = 5, e.g = 5
    assert(nonzero == 7, "struct not fully zeroed");
}
