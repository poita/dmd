import kir, core.stdc.stdio;
void main(string[] a)
{
    import std.string : toStringz; import std.algorithm, std.range;
    load(a[1].toStringz);
    printf("funcs %zu nodes %zu blocks %zu syms %zu globs %zu\n", funcs.length, nodes.length, blks.length, syms.length, globs.length);
    ulong other = 0, tot = 0;
    auto idx = iota(256).array; idx.sort!((x, y) => rawhist[x] > rawhist[y]);
    foreach (i; idx) { if (!rawhist[i]) break; tot += rawhist[i]; if (opmap[i] == E.other) other += rawhist[i]; }
    printf("unmapped ops: %.2f%% of nodes\n", 100.0 * other / tot);
    foreach (i; idx[0 .. 60]) if (rawhist[i]) printf("%s%s:%.1f%% ", rawnames[i].toStringz, opmap[i] == E.other ? "(!)".ptr : "".ptr, 100.0 * rawhist[i] / tot);
    printf("\n");
    ulong[32] bch; foreach (b; blks) bch[b.bc]++; foreach (i, c; bch) if (c) printf("bc%zu:%llu ", i, c); printf("\n");
}
