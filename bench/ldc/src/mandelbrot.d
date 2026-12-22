/// mandelbrot: scalar double loop with an early exit
import bench;
nothrow @nogc:

extern(C) void setup() {}

int escape(double cr, double ci, int limit) @safe
{
    double zr = 0, zi = 0;
    int n;
    while (n < limit)
    {
        const r2 = zr * zr, i2 = zi * zi;
        if (r2 + i2 > 4) break;
        zi = 2 * zr * zi + ci;
        zr = r2 - i2 + cr;
        n++;
    }
    return n;
}

extern(C) ulong kernel()
{
    ulong sum;
    foreach (y; 0 .. 200)
        foreach (x; 0 .. 200)
            sum = sum * 3 + escape(x * (3.0 / 200) - 2.25, y * (2.5 / 200) - 1.25, 200);
    return sum;
}
