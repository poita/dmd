/// n-body simulation: struct of doubles, sqrt, a constant-trip loop nest
import bench;
import core.math : sqrt;
nothrow @nogc:

struct Body { double x, y, z, vx, vy, vz, mass; }

enum double pi = 3.141592653589793, solarMass = 4 * pi * pi, days = 365.24;
__gshared Body[5] sys;

extern(C) void setup() {}

void energyOffset(ref Body[5] b) @safe
{
    double px = 0, py = 0, pz = 0;
    foreach (ref q; b) { px += q.vx * q.mass; py += q.vy * q.mass; pz += q.vz * q.mass; }
    b[0].vx = -px / solarMass; b[0].vy = -py / solarMass; b[0].vz = -pz / solarMass;
}

void advance(Body[] b, double dt) @safe
{
    foreach (i; 0 .. b.length)
    {
        auto bi = &b[i];
        foreach (ref q; b[i + 1 .. $])
        {
            const dx = bi.x - q.x, dy = bi.y - q.y, dz = bi.z - q.z;
            const d2 = dx * dx + dy * dy + dz * dz;
            const mag = dt / (d2 * sqrt(d2));
            bi.vx -= dx * q.mass * mag; bi.vy -= dy * q.mass * mag; bi.vz -= dz * q.mass * mag;
            q.vx += dx * bi.mass * mag; q.vy += dy * bi.mass * mag; q.vz += dz * bi.mass * mag;
        }
    }
    foreach (ref q; b) { q.x += dt * q.vx; q.y += dt * q.vy; q.z += dt * q.vz; }
}

double energy(const Body[] b) @safe
{
    double e = 0;
    foreach (i, ref q; b)
    {
        e += 0.5 * q.mass * (q.vx * q.vx + q.vy * q.vy + q.vz * q.vz);
        foreach (ref r; b[i + 1 .. $])
        {
            const dx = q.x - r.x, dy = q.y - r.y, dz = q.z - r.z;
            e -= q.mass * r.mass / sqrt(dx * dx + dy * dy + dz * dz);
        }
    }
    return e;
}

extern(C) ulong kernel()
{
    sys = [
        Body(0, 0, 0, 0, 0, 0, solarMass),
        Body(4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01, 1.66007664274403694e-03 * days, 7.69901118419740425e-03 * days, -6.90460016972063023e-05 * days, 9.54791938424326609e-04 * solarMass),
        Body(8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01, -2.76742510726241119e-03 * days, 4.99852801234917238e-03 * days, 2.30417297573763929e-05 * days, 2.85885980666130812e-04 * solarMass),
        Body(1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01, 2.96460137564761618e-03 * days, 2.37847173959480950e-03 * days, -2.96589568540237556e-05 * days, 4.36624404335156298e-05 * solarMass),
        Body(1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01, 2.68067772490389322e-03 * days, 1.62824170038242295e-03 * days, -9.51592254519715870e-05 * days, 5.15138902046611451e-05 * solarMass)];
    energyOffset(sys);
    foreach (i; 0 .. 200_000) advance(sys[], 0.01);
    return bits(energy(sys[]));
}
