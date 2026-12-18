// A compare whose only use is a select hoisted out of the compare's block is
// made with the select, and not also where it is.

struct Teams
{
    ubyte[16] teams;
    ubyte teamOf(ubyte p) const { return p < teams.length ? teams[p] : p; }
    bool allied(ubyte a, ubyte b) const { return teamOf(a) == teamOf(b); }
}

// the one cset left is the hoisted test of owner against the table's length
int no1_cset_countAllied(ref const Teams t, ubyte owner, uint n)
{
    int c;
    foreach (ubyte p; 0 .. cast(ubyte) n)
        if (t.allied(p, owner))
            c++;
    return c;
}

void main()
{
    Teams t;
    foreach (i, ref x; t.teams)
        x = cast(ubyte)(i % 3);
    assert(no1_cset_countAllied(t, 4, 16) == 5);
    assert(no1_cset_countAllied(t, 20, 30) == 1);
    assert(no1_cset_countAllied(t, 2, 0) == 0);
}
