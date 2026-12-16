// The generated __xtoHash adds integral fields directly (no TypeInfo call);
// the hash must equal the one the TypeInfo of each field gives.
// The generated __xopEquals compares the fields directly (same as this.tupleof == p.tupleof).
enum E : short { a = -5, b = 7 }
struct S { int x; float f; long l; bool b; char c; byte by; E e; wchar w; dchar d; ushort us; ulong ul; }
struct U { short s; double d; }

size_t expected(ref const S s)
{
    size_t h = 0;
    foreach (i, T; typeof(s.tupleof))
        h = h * 33 + typeid(const(T)).getHash(cast(const void*)&s.tupleof[i]);
    return h;
}

void main()
{
    S s = S(-3, 1.5f, -1234567890123L, true, 'z', -7, E.a, 'w', 'd', 65000, ulong.max - 3);
    assert(typeid(S).getHash(&s) == expected(s));
    S z;
    z.f = 0;
    assert(typeid(S).getHash(&z) == expected(z));
    U u = U(-1, -0.0);
    U v = U(-1, 0.0);
    assert(typeid(U).getHash(&u) == typeid(U).getHash(&v));
    assert(typeid(U).getHash(&u) == typeid(short).getHash(&u.s) * 33 + typeid(double).getHash(&u.d));

    S a = s, b = s, n = s;
    a.f = -0.0f; b.f = 0.0f; n.f = float.nan;
    assert(typeid(S).equals(&a, &b));
    assert(!typeid(S).equals(&n, &n));
    b.l++;
    assert(!typeid(S).equals(&a, &b));
}
