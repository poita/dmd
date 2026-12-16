/// Execution check: run the kernel's code for the synthetic functions and print results in the format of refmain.d
module krun;
import kir, kssa, kopt, kcg, core.stdc.stdio, core.stdc.string;
alias KF0 = extern (C) int function(int, int);
alias KF1 = extern (C) int function(int, size_t, int*);
alias KF2 = extern (C) int function(size_t, int*, int);
alias KF3 = extern (C) ulong function(ulong, size_t, ubyte*);
alias KF4 = extern (C) ulong function(size_t, ubyte*, ulong);
alias KF5 = extern (C) float function(size_t, float*, float);
alias KF6 = extern (C) void function(float, size_t, float*, size_t, float*, size_t, float*);
alias KF7 = extern (C) void function(size_t, float*, size_t, float*, size_t, float*, float);
import core.sys.posix.sys.mman;

__gshared uint[] funcCode, funcRel0, funcRel1; __gshared bool[] funcOk;
__gshared int[64] iarr; __gshared ubyte[64] barr; __gshared float[64] fa, fb, fd;

bool endsWith(const(char)[] s, string suf) { return s.length >= suf.length && s[$ - suf.length .. $] == suf; }

void runAll(bool swap, bool bench = false)
{
    uint[const(char)[]] byName;
    foreach (fi; 0 .. funcs.length) if (funcCode[fi] != uint.max && str(funcs[fi].name) !in byName) byName[str(funcs[fi].name).idup] = cast(uint)fi;
    // a function is runnable if it and everything it calls is fully supported
    auto runnable = funcOk.dup;
    foreach (fi; 0 .. funcs.length) foreach (r; funcRel0[fi] .. funcRel1[fi]) if (relocs[r].kind != 0) runnable[fi] = false;
    for (bool changed = true; changed; )
    {
        changed = false;
        foreach (fi; 0 .. funcs.length)
        {
            if (!runnable[fi]) continue;
            foreach (r; funcRel0[fi] .. funcRel1[fi])
            {
                auto p = str(globs[relocs[r].glob].name) in byName;
                if (!p || !runnable[*p]) { runnable[fi] = false; changed = true; break; }
            }
        }
    }
    auto mem = cast(ubyte*)mmap(null, code.n + 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON, -1, 0);
    memcpy(mem, code.p, code.n);
    foreach (fi; 0 .. funcs.length)
    {
        if (!runnable[fi]) continue;
        foreach (r; funcRel0[fi] .. funcRel1[fi])
        {
            const target = funcCode[byName[str(globs[relocs[r].glob].name)]];
            *cast(int*)(mem + relocs[r].at) = cast(int)(target - (relocs[r].at + 4));
        }
    }
    foreach (i; 0 .. 64) { iarr[i] = i * 7 - 20; barr[i] = cast(ubyte)(i * 37 + 11); fa[i] = i * 0.5f - 3; fb[i] = 10 - i * 0.25f; }
    if (bench)
    {
        import core.sys.posix.time;
        static ulong now() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1_000_000_000UL + t.tv_nsec; }
        enum R = 20000;
        foreach (fi; 0 .. funcs.length)
        {
            if (!runnable[fi]) continue;
            const nm = str(funcs[fi].name);
            if (byName[nm] != fi) continue;
            void* p = mem + funcCode[fi];
            ulong best = ulong.max;
            foreach (rep; 0 .. 5)
            {
                const t0 = now();
                if (nm.endsWith("FiiZi")) { auto f = cast(KF0)p; int s; foreach (r; 0 .. R) s += f(77 + (r & 7), 12345 + r); }
                else if (nm.endsWith("FAiiZi")) { auto f = cast(KF1)p; int s; foreach (r; 0 .. R) s += f(r, 64, iarr.ptr); }
                else if (nm.endsWith("FAxhmZm")) { auto f = cast(KF3)p; ulong s; foreach (r; 0 .. R) s += f(r, 64, barr.ptr); }
                else if (nm.endsWith("FAxffZf")) { auto f = cast(KF5)p; float s = 0; foreach (r; 0 .. R) s += f(64, fa.ptr, 0.5f); }
                else if (nm.endsWith("FAfAxfQdfZv")) { auto f = cast(KF6)p; foreach (r; 0 .. R) f(0.25f, 64, fb.ptr, 40, fa.ptr, 64, fd.ptr); }
                else break;
                const t = now() - t0; if (t < best) best = t;
            }
            if (best != ulong.max) printf("%s %llu\n", nm.ptr, best);
        }
        return;
    }
    uint nrun = 0;
    foreach (fi; 0 .. funcs.length)
    {
        if (!runnable[fi]) continue;
        const nm = str(funcs[fi].name);
        if (byName[nm] != fi) continue;
        void* p = mem + funcCode[fi];
        if (nm.endsWith("FiiZi"))
        {
            auto f = cast(KF0)p;
            printf("%s", nm.ptr);
            foreach (a; [0, 1, -7, 100, 12345]) foreach (b; [0, 3, 9, -2, 77]) printf(" %d", swap ? f(b, a) : f(a, b));
            printf("\n"); nrun++;
        }
        else if (nm.endsWith("FAiiZi"))
        {
            printf("%s", nm.ptr);
            foreach (n; [0, 1, 5, 64]) foreach (k; [-100, 0, 50, 1000])
                printf(" %d", swap ? (cast(KF1)p)(k, n, iarr.ptr) : (cast(KF2)p)(n, iarr.ptr, k));
            printf("\n"); nrun++;
        }
        else if (nm.endsWith("FAxhmZm"))
        {
            printf("%s", nm.ptr);
            foreach (n; [0, 1, 2, 3, 7, 64]) foreach (s; [0UL, 1UL, 0xDEADBEEFCAFEUL])
                printf(" %llx", swap ? (cast(KF3)p)(s, n, barr.ptr) : (cast(KF4)p)(n, barr.ptr, s));
            printf("\n"); nrun++;
        }
        else if (nm.endsWith("FAxffZf"))
        {
            printf("%s", nm.ptr);
            foreach (n; [0, 1, 5, 64]) foreach (k; [-1.0f, 0.5f, 4.0f])
                printf(" %a", cast(double)(cast(KF5)p)(n, fa.ptr, k));
            printf("\n"); nrun++;
        }
        else if (nm.endsWith("FAfAxfQdfZv"))
        {
            printf("%s", nm.ptr);
            foreach (n; [0, 3, 64]) foreach (nb; [0, 2, 64])
            {
                fd[] = 0;
                if (swap) (cast(KF6)p)(0.25f, nb, fb.ptr, 40, fa.ptr, n, fd.ptr);
                else (cast(KF7)p)(n, fd.ptr, 40, fa.ptr, nb, fb.ptr, 0.25f);
                float s = 0; foreach (x; fd) s += x; printf(" %a", cast(double)s);
            }
            printf("\n"); nrun++;
        }
    }
    fprintf(stderr, "ran %u functions\n", nrun);
}
