import core.stdc.stdio, core.sys.posix.time;
import m0;
__gshared int[64] iarr; __gshared ubyte[64] barr; __gshared float[64] fa, fb, fd;
ulong now() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1_000_000_000UL + t.tv_nsec; }
enum R = 20000;
void main()
{
    foreach (i; 0 .. 64) { iarr[i] = i * 7 - 20; barr[i] = cast(ubyte)(i * 37 + 11); fa[i] = i * 0.5f - 3; fb[i] = 10 - i * 0.25f; }
    static foreach (name; __traits(allMembers, m0))
    {{
        static if (is(typeof(&__traits(getMember, m0, name)) F))
        {
            alias f = __traits(getMember, m0, name);
            static __gshared F fp = &f;
            ulong best = ulong.max;
            static if (is(F == int function(int, int)))
            {
                foreach (rep; 0 .. 5) { const t0 = now(); int s; foreach (r; 0 .. R) s += fp(12345 + r, 77 + (r & 7)); const t = now() - t0; if (t < best) best = t; }
                printf("%s %llu\n", f.mangleof.ptr, best);
            }
            else static if (is(F == int function(int[], int)))
            {
                foreach (rep; 0 .. 5) { const t0 = now(); int s; foreach (r; 0 .. R) s += fp(iarr[0 .. 64], r); const t = now() - t0; if (t < best) best = t; }
                printf("%s %llu\n", f.mangleof.ptr, best);
            }
            else static if (is(F == ulong function(const(ubyte)[], ulong)))
            {
                foreach (rep; 0 .. 5) { const t0 = now(); ulong s; foreach (r; 0 .. R) s += fp(barr[0 .. 64], r); const t = now() - t0; if (t < best) best = t; }
                printf("%s %llu\n", f.mangleof.ptr, best);
            }
            else static if (is(F == float function(const(float)[], float)))
            {
                foreach (rep; 0 .. 5) { const t0 = now(); float s = 0; foreach (r; 0 .. R) s += fp(fa[0 .. 64], 0.5f); const t = now() - t0; if (t < best) best = t; }
                printf("%s %llu\n", f.mangleof.ptr, best);
            }
            else static if (is(F == void function(float[], const(float)[], const(float)[], float)))
            {
                foreach (rep; 0 .. 5) { const t0 = now(); foreach (r; 0 .. R) fp(fd[0 .. 64], fa[0 .. 40], fb[0 .. 64], 0.25f); const t = now() - t0; if (t < best) best = t; }
                printf("%s %llu\n", f.mangleof.ptr, best);
            }
        }
    }}
}
