// A constructor with more arguments than registers is inlined: the arguments it
// takes on the stack become locals of the caller, which are held in registers.

struct Unit { ubyte role; float x; }

struct RoleRange
{
    private const(Unit)[] live;
    private const(uint)[] at;
    private bool listed;
    private const(ubyte)[] masks;
    private ubyte role;
    private size_t i;

    this(const(Unit)[] live, const(uint)[] at, bool listed, const(ubyte)[] masks, ubyte role)
    {
        this.live = live;
        this.at = at;
        this.listed = listed;
        this.masks = masks;
        this.role = role;
        if (!listed)
            skip();
    }

    bool empty() const => listed ? at.length == 0 : i >= live.length;
    ref const(Unit) front() => listed ? live[at[0]] : live[i];
    void popFront()
    {
        if (listed) { at = at[1 .. $]; return; }
        ++i;
        skip();
    }
    private void skip()
    {
        while (i < live.length && !(masks[live[i].role] & role))
            ++i;
    }
}

float no0_str_sumRole(const(Unit)[] live, const(uint)[] at, bool listed, const(ubyte)[] masks, ubyte role)
{
    float s = 0;
    foreach (ref u; RoleRange(live, at, listed, masks, role))
        s += u.x;
    return s;
}

void main()
{
    const Unit[4] units = [Unit(0, 1), Unit(1, 2), Unit(2, 4), Unit(1, 8)];
    const ubyte[3] masks = [1, 2, 6];
    const uint[2] at = [3, 0];
    assert(no0_str_sumRole(units[], null, false, masks[], 2) == 14);
    assert(no0_str_sumRole(units[], null, false, masks[], 4) == 4);
    assert(no0_str_sumRole(units[], at[], true, masks[], 2) == 9);
}
