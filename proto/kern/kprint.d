module kprint;
import kir, kssa, kopt, kcg, core.stdc.stdio;
void printFunc()
{
    printf("func %s  blocks %u ins %u\n", str(F.name).ptr, B.n, ins.n);
    foreach (i; 0 .. F.nsym) { auto s = &syms[F.sym0 + i]; printf("  sym %u class %u tyb %x fl %x size %u state %u\n", i, s.sclass, s.tyb, s.fl, s.size, symState[i]); }
    foreach (k; 0 .. F.nnode) { auto n = &nodes[F.node0 + k]; if ((n.op == E.var || n.op == E.relconst) && n.sym >= 0) printf("  node %s sym %d off %lld sz %u fl %x parent %s\n", n.op == E.var ? "var".ptr : "relconst".ptr, n.sym, n.off, n.sz, n.fl, k ? rawnames[n[-1].rawop].ptr : "".ptr); }
    foreach (ri; 0 .. rpoList.n)
    {
        const bi = rpoList[ri]; auto blk = &B[bi];
        printf(" B%u (loop %d, idom %d) preds:", bi, blk.loop, blk.idom);
        for (uint e = blk.predHead; e != none; e = edges[e].next) printf(" B%u", edges[e].from);
        printf("\n");
        void pr(uint v)
        {
            auto i = &ins[v];
            if (!(i.fl & Flive)) return;
            printf("   %c%c v%u = ", (i.fl & Ffused) ? 'f' : ' ', (i.fl & Fhoisted) ? 'h' : ' ', v);
            static immutable string[] nm = ["nop","copy","konst","param","phi","frameaddr","globaddr","add","sub","mul","and","or","xor","shl","shr","sar","rol","neg","not","sext","zext","cmp","select","sdiv","udiv","smod","umod","fadd","fsub","fmul","fdiv","fneg","fcmp","cvt","funary","load","store","call","callhi","memcpy","opaque"];
            printf("%s.t%u ", nm[i.op].ptr, i.ty);
            if (i.op == Op.phi) { foreach (k; 0 .. i.b) printf("v%u ", phiops[i.a + k]); }
            else if (i.op == Op.call || i.op == Op.opaque) { if (i.c != none && i.op == Op.call) printf("%s ", str(globs[i.c].name).ptr); foreach (k; 0 .. i.b) printf("v%u ", args[i.a + k]); }
            else printf("v%u v%u c=%d", i.a, i.b, cast(int)i.c);
            if (v < regOf.n && producesValue(*i)) printf("   -> r%d slot %d end %u pos %u", regOf[v], slotOf[v], iend[v], pos[v]);
            printf("\n");
        }
        for (uint p = blk.phiHead; p != none; p = phiNext[p]) pr(p);
        foreach (v; blk.first .. blk.last) if (!(ins[v].fl & Fhoisted) && ins[v].op != Op.phi) pr(v);
        for (uint h = blk.hoistHead; h != none; h = hoistNext[h]) pr(h);
        printf("   term %d cond v%d -> B%d B%d\n", blk.term, blk.cond, blk.s0, blk.s1);
    }
    foreach (v; 0 .. ins.n) if (isVirtual(ins[v].op) && (ins[v].fl & Flive)) printf("   v%u = %s %lld sym %d\n", v, ins[v].op == Op.konst ? "konst".ptr : "addr".ptr, cast(long)constVal(v), ins[v].c);
}
