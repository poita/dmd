/// binary trees: recursion, malloc and pointer chasing
import bench;
import core.stdc.stdlib : malloc, free;
nothrow @nogc:

struct Node { Node* l, r; }

extern(C) void setup() {}

Node* make(int depth)
{
    auto n = cast(Node*)malloc(Node.sizeof);
    if (depth) { n.l = make(depth - 1); n.r = make(depth - 1); }
    else n.l = n.r = null;
    return n;
}
int check(const Node* n) { return n.l ? 1 + check(n.l) + check(n.r) : 1; }
void drop(Node* n) { if (n.l) { drop(n.l); drop(n.r); } free(n); }

extern(C) ulong kernel()
{
    ulong sum;
    auto longLived = make(14);
    for (int d = 4; d <= 14; d += 4)
        foreach (i; 0 .. 1 << (14 - d + 4)) { auto t = make(d); sum += check(t); drop(t); }
    sum += check(longLived);
    drop(longLived);
    return sum;
}
