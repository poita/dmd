// REQUIRED_ARGS: -O
// PERMUTE_ARGS: -inline -release
// Functions nested in another, inlined into each other before the frame of the outer one is laid out:
// only those that hand on the pointer to the frame can be, not those that use variables in it.

pragma(inline, false) void use(void*) {}

// a destructor inlined by the front end into a template that is not nested itself
void destructor()
{
    long pad = 3;
    int count;
    struct S { int i; ~this() { count++; } }
    {
        S s = S(5);
        destroy!false(s);
        assert(count == 1 && s.i == 5);
    }
    use(&pad);
    assert(count == 2 && pad == 3);
}

// the variable is used in the initializer of a temporary (postblit)
struct P { bool on; this(this) { copies++; } ~this() { copies--; } }
__gshared int copies;

auto staticArray(U, size_t n)(U[] a)
{
    auto ret = (() @trusted { U[n] all = void; return all; }());
    foreach (i; 0 .. n) ret[i].on = a[i].on;
    return (() @trusted => cast(U[n]) ret)();
}

void initializer()
{
    P[5] a;
    a[3].on = true;
    auto b = staticArray!(P, 5)(a[]);
    foreach (i; 0 .. 5) assert(b[i].on == (i == 3));
}

// templates that pass on a function literal, which uses `this` and a parameter of the outer function
bool find(alias pred, T)(T[] a) { foreach (x; a) if (pred(x)) return true; return false; }
template any(alias pred) { bool any(T)(T[] a) { return find!pred(a); } }
template canFind(alias pred) { bool canFind(T)(T[] a) { return any!pred(a); } }

struct Code
{
    uint[] ir;
    uint[] stack;
    bool isOpen(uint n) { return stack[1 .. $].canFind!(fix => ir[fix] >> 24 == 0xb0 && (ir[fix] & 0xffffff) == n); }
}

pragma(inline, false) bool open(ref Code c, uint n) { return c.isOpen(n); }

void main()
{
    destructor();
    initializer();
    auto c = Code([1, 0xb000_0001, 0xb000_0002, 7], [0, 1, 2]);
    assert(open(c, 1) && open(c, 2) && !open(c, 0) && !open(c, 7));
}
