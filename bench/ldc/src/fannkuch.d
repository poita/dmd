/// fannkuch-redux: small integer arrays, reversals, unpredictable short loops
import bench;
nothrow @nogc:

extern(C) void setup() {}

int fannkuch(int n, out int checksum) @safe
{
    int[16] perm, perm1, count;
    int maxFlips, permCount, r = n;
    foreach (i; 0 .. n) perm1[i] = i;
    for (;;)
    {
        while (r != 1) { count[r - 1] = r; r--; }
        foreach (i; 0 .. n) perm[i] = perm1[i];
        int flips;
        for (int k = perm[0]; k != 0; k = perm[0])
        {
            for (int i = 0, j = k; i < j; i++, j--) { const t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
            flips++;
        }
        if (flips > maxFlips) maxFlips = flips;
        checksum += permCount % 2 == 0 ? flips : -flips;
        for (;;)
        {
            if (r == n) return maxFlips;
            const p0 = perm1[0];
            foreach (i; 0 .. r) perm1[i] = perm1[i + 1];
            perm1[r] = p0;
            if (--count[r] > 0) break;
            r++;
        }
        permCount++;
    }
}

extern(C) ulong kernel()
{
    int cs;
    const m = fannkuch(9, cs);
    return (cast(ulong)cs << 32) | m;
}
