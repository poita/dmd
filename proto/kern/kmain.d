import kir, kssa, kopt, kcg, kprint, krun;
__gshared const(char)* dumpName;
import core.stdc.stdio;
import ldc.intrinsics : llvm_readcyclecounter;

__gshared ulong[8] tStage;

void compileAll(int upto)
{
    funcCode.length = funcs.length; funcOk.length = funcs.length; funcRel0.length = funcs.length; funcRel1.length = funcs.length;
    foreach (fi; 0 .. funcs.length)
    {
        ulong t0 = llvm_readcyclecounter();
        funcCode[fi] = uint.max;
        if (!buildSsa(&funcs[fi])) continue;
        ulong t1 = llvm_readcyclecounter(); tStage[0] += t1 - t0;
        if (upto < 1) continue;
        analyzeCfg();
        ulong t2 = llvm_readcyclecounter(); tStage[1] += t2 - t1;
        if (upto < 2) continue;
        gvnLicm();
        ulong t3 = llvm_readcyclecounter(); tStage[2] += t3 - t2;
        dce();
        ulong t4 = llvm_readcyclecounter(); tStage[3] += t4 - t3;
        if (upto < 3) continue;
        layout(); liveness();
        ulong t5 = llvm_readcyclecounter(); tStage[4] += t5 - t4;
        regalloc();
        ulong t6 = llvm_readcyclecounter(); tStage[5] += t6 - t5;
        if (upto < 4) continue;
        funcRel0[fi] = relocs.n;
        funcCode[fi] = emit();
        funcRel1[fi] = relocs.n;
        if (dumpName) { import core.stdc.string : strstr; if (strstr(str(funcs[fi].name).ptr, dumpName)) { printFunc(); auto f = fopen("/tmp/kfunc.bin", "wb"); fwrite(code.p + funcCode[fi], 1, code.n - funcCode[fi], f); fclose(f); } }
        funcOk[fi] = !funcUnsupported;
        ulong t7 = llvm_readcyclecounter(); tStage[6] += t7 - t6;
        statLive += order.n - rpoList.n;
    }
}
__gshared ulong statLive;

void main(string[] a)
{
    import std.string : toStringz; import std.conv : to; import core.time;
    load(a[1].toStringz);
    if (a.length > 4) dumpName = a[4].toStringz;
    if (a.length > 2 && (a[2] == "run" || a[2] == "runswap" || a[2] == "bench")) { compileAll(4); runAll(a[2] != "run", a[2] == "bench"); return; }
    const reps = a.length > 2 ? a[2].to!int : 1;
    const upto = a.length > 3 ? a[3].to!int : 4;
    double best = 1e9;
    foreach (r; 0 .. reps)
    {
        tStage[] = 0; code.n = 0; relocs.n = 0;
        statNodes = statIns = statPhis = statFolded = statCse = statGvn = statHoisted = statLoadFwd = statSkipped = 0;
        statFusedLoad = statSpills = statMoves = statCodeBytes = statFusedCmp = statFusedAddr = statLive = 0;
        const t0 = MonoTime.currTime;
        compileAll(upto);
        const dt = (MonoTime.currTime - t0).total!"nsecs" / 1e9;
        if (dt < best) best = dt;
    }
    { auto f = fopen("/tmp/kcode.bin", "wb"); fwrite(code.p, 1, code.n, f); fclose(f); }
    ulong tot = 0; foreach (t; tStage) tot += t;
    uint nok = 0; foreach (ok; funcOk) nok += ok;
    printf("functions %zu (fully supported %u, skipped %llu)  input nodes %zu\n", funcs.length, nok, statSkipped, nodes.length);
    printf("ssa instructions created %llu, live after opt %llu, phis %llu; folded %llu, local cse %llu, load fwd %llu, gvn %llu, hoisted %llu\n",
        statIns, statLive, statPhis, statFolded, statCse, statLoadFwd, statGvn, statHoisted);
    printf("code bytes %llu, spills %llu, moves %llu, fused cmp %llu, fused addr %llu, fused loads %llu\n", statCodeBytes, statSpills, statMoves, statFusedCmp, statFusedAddr, statFusedLoad);
    printf("best wall %.1f ms: %.1f ns per input node, %.2f M nodes/s, %.1f MB code/s\n", best * 1e3, best * 1e9 / nodes.length, nodes.length / best / 1e6, statCodeBytes / best / 1e6);
    static immutable names = ["build ssa", "cfg/dom/loops", "gvn+licm", "dce", "layout+liveness", "regalloc", "emit"];
    foreach (i, nm; names) printf("  %-16s %5.1f%%  %6.1f cycles/node\n", nm.ptr, 100.0 * tStage[i] / tot, cast(double)tStage[i] / nodes.length);
    printf("  total            %6.1f cycles/node\n", cast(double)tot / nodes.length);
}
