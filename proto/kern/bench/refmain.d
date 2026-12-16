import core.stdc.stdio;
import m0;

__gshared int[64] iarr; __gshared ubyte[64] barr; __gshared float[64] fa, fb, fd;

void main()
{
    foreach (i; 0 .. 64) { iarr[i] = i * 7 - 20; barr[i] = cast(ubyte)(i * 37 + 11); fa[i] = i * 0.5f - 3; fb[i] = 10 - i * 0.25f; }
    static foreach (name; __traits(allMembers, m0))
    {{
        static if (is(typeof(&__traits(getMember, m0, name)) F))
        {
            alias f = __traits(getMember, m0, name);
            static if (is(F == int function(int, int)))
            {
                printf("%s", f.mangleof.ptr);
                foreach (a; [0, 1, -7, 100, 12345]) foreach (b; [0, 3, 9, -2, 77]) printf(" %d", f(a, b));
                printf("\n");
            }
            else static if (is(F == int function(int[], int)))
            {
                printf("%s", f.mangleof.ptr);
                foreach (n; [0, 1, 5, 64]) foreach (k; [-100, 0, 50, 1000]) printf(" %d", f(iarr[0 .. n], k));
                printf("\n");
            }
            else static if (is(F == ulong function(const(ubyte)[], ulong)))
            {
                printf("%s", f.mangleof.ptr);
                foreach (n; [0, 1, 2, 3, 7, 64]) foreach (s; [0UL, 1UL, 0xDEADBEEFCAFEUL]) printf(" %llx", f(barr[0 .. n], s));
                printf("\n");
            }
            else static if (is(F == float function(const(float)[], float)))
            {
                printf("%s", f.mangleof.ptr);
                foreach (n; [0, 1, 5, 64]) foreach (k; [-1.0f, 0.5f, 4.0f]) printf(" %a", cast(double)f(fa[0 .. n], k));
                printf("\n");
            }
            else static if (is(F == void function(float[], const(float)[], const(float)[], float)))
            {
                printf("%s", f.mangleof.ptr);
                foreach (n; [0, 3, 64]) foreach (nb; [0, 2, 64]) { fd[] = 0; f(fd[0 .. n], fa[0 .. 40], fb[0 .. nb], 0.25f); float s = 0; foreach (x; fd) s += x; printf(" %a", cast(double)s); }
                printf("\n");
            }
        }
    }}
}
