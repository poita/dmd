#!/usr/bin/env python3
"""Run-time comparison of odmd's code with LDC's. See README.md.

usage: run.py --dmd DMD --ldc LDC2 [--arch x64,arm64] [--only a,b] [--ms 300] [--qemu DIR] [--save F] [--base F]
"""
import argparse, json, math, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
ap = argparse.ArgumentParser()
ap.add_argument("--dmd", required=True)
ap.add_argument("--ldc", required=True)
ap.add_argument("--arch", default="x64,arm64")
ap.add_argument("--only", default="")
ap.add_argument("--ms", type=int, default=300, help="time spent on each measurement")
ap.add_argument("--rounds", type=int, default=3, help="interleaved timing rounds (best counts)")
ap.add_argument("--no-time", action="store_true", help="instruction counts only")
ap.add_argument("--qemu", default="", help="directory with qemu-x86_64, qemu-aarch64 and insncount.so")
ap.add_argument("--work", default="/tmp/ldcbench")
ap.add_argument("--phobos", default="", help="Phobos source directory, for the benchmarks that import std")
ap.add_argument("--save", default="", help="write the numbers as JSON")
ap.add_argument("--base", default="", help="JSON of an earlier run to compare odmd's instruction counts with")
ap.add_argument("--jobs", type=int, default=os.cpu_count())
a = ap.parse_args()

env = dict(os.environ)
env.setdefault("DMD_KERN", "1")
names = sorted(f[:-2] for f in os.listdir(here + "/src") if f.endswith(".d") and f != "bench.d")
if a.only: names = [n for n in names if n in a.only.split(",")]
druntime = os.path.realpath(here + "/../../druntime/import")
phobos = a.phobos or os.path.realpath(here + "/../../../phobos")

def sh(cmd, **kw): return subprocess.run(cmd, capture_output=True, text=True, **kw)

def build(job):
    arch, comp, n = job
    d = f"{a.work}/{arch}"; os.makedirs(d, exist_ok=True)
    exe = f"{d}/{n}.{comp}"; src = [f"{here}/src/{n}.d", f"{here}/src/bench.d"]
    if comp == "odmd":
        cmd = [a.dmd, "-conf=", f"-I{druntime}", f"-I{phobos}", "-O", "-release", "-inline", "-betterC", "-j=1"]
        cmd += ["-marm64"] if arch == "arm64" else ["-fPIC"]     # (no GOT relocations for Linux arm64 yet)
    else:   # no contraction to fused multiply-add: odmd never does it, and results must match
        cmd = [a.ldc, "-O3", "-release", "-betterC", "-fp-contract=off", "-oq", f"-od={d}/{n}.o"]
        if arch == "x64": cmd += ["-relocation-model=pic"]
        if arch == "arm64": cmd += ["-mtriple=aarch64-linux-gnu", "-relocation-model=static"]
    r = sh(cmd + ["-c", f"-of={exe}.o", f"-I{here}/src"] + src, env=env)
    if r.returncode: return job, "compile: " + (r.stderr + r.stdout)[-400:]
    cc = "aarch64-linux-gnu-gcc" if arch == "arm64" else "cc"
    static = ["-static"] if arch == "arm64" else ["-pie"]
    r = sh([cc] + static + ["-o", exe, exe + ".o", "-lm"])
    return job, "link: " + r.stderr[-400:] if r.returncode else ""

def count(job):
    arch, comp, n = job
    q = "qemu-aarch64" if arch == "arm64" else "qemu-x86_64"
    try: r = sh([f"{a.qemu}/{q}", "-plugin", f"{a.qemu}/insncount.so", "-d", "plugin", f"{a.work}/{arch}/{n}.{comp}"], timeout=30)
    except subprocess.TimeoutExpired: return job, "timed out", 0
    m = re.search(r"insns (\d+)", r.stderr)
    return job, r.stdout.split()[0] if r.stdout else f"failed ({r.returncode})", int(m[1]) if m else 0

archs = a.arch.split(",")
jobs = [(ar, c, n) for ar in archs for n in names for c in ("odmd", "ldc")]
bad = {}
res = {}
with ThreadPoolExecutor(a.jobs) as ex:
    for job, err in ex.map(build, jobs):
        if err: bad[job] = err; print(f"{job[2]} {job[0]} {job[1]}: {err}", file=sys.stderr)
    jobs = [j for j in jobs if j not in bad]
    if a.qemu:
        for job, out, n in ex.map(count, jobs): res["/".join(job)] = {"out": out, "insns": n}
if not a.no_time and "x64" in archs:    # one at a time, the two compilers' programs interleaved
    for rnd in range(a.rounds):
        for j in jobs:
            if j[0] != "x64": continue
            r = sh([f"{a.work}/x64/{j[2]}.{j[1]}", str(a.ms // a.rounds)])
            e = res.setdefault("/".join(j), {"insns": 0})
            if r.returncode or not r.stdout: e["out"] = f"failed ({r.returncode})"; continue
            e["out"], ns = r.stdout.split()[0], int(r.stdout.split()[1])
            e["ns"] = min(ns, e.get("ns", ns))
base = json.load(open(a.base)) if a.base else {}

def geo(v): return math.exp(sum(map(math.log, v)) / len(v)) if v else float("nan")
cols = []
if "x64" in archs:
    if not a.no_time: cols.append(("x64 time", "x64", "ns", 1e6, "ms"))
    if a.qemu: cols.append(("x64 instr", "x64", "insns", 1e6, "M"))
if "arm64" in archs and a.qemu: cols.append(("arm64 instr", "arm64", "insns", 1e6, "M"))
print("%-14s" % "" + "".join("%30s" % c[0] for c in cols))
print("%-14s" % "benchmark" + "".join("%10s%10s%10s" % ("odmd", "ldc", "ratio") for c in cols))
ratios = [[] for c in cols]; deltas = [[] for c in cols]
for n in names:
    line = "%-14s" % n
    for k, (t, ar, key, div, unit) in enumerate(cols):
        o, l = res.get(f"{ar}/odmd/{n}", {}), res.get(f"{ar}/ldc/{n}", {})
        if not o.get(key) or not l.get(key): line += "%30s" % "-"; continue
        q = o[key] / l[key]; ratios[k].append(q)
        line += "%10.2f%10.2f%10.2f" % (o[key] / div, l[key] / div, q)
        if (b := base.get(f"{ar}/odmd/{n}", {}).get(key)): deltas[k].append(o[key] / b)
        if o["out"] != l["out"]: line += " WRONG RESULT"
    if base:
        for k, (t, ar, key, div, unit) in enumerate(cols):
            b = base.get(f"{ar}/odmd/{n}", {}).get(key); o = res.get(f"{ar}/odmd/{n}", {}).get(key)
            if b and o and abs(o / b - 1) > (0.05 if key == "ns" else 0.003): line += "  %s %+.1f%%" % (t, 100 * (o / b - 1))
    print(line)
print("%-14s" % "geomean" + "".join("%30.3f" % geo(r) for r in ratios))
if base: print("%-14s" % "odmd vs base" + "".join("%30.3f" % geo(r) for r in deltas))
if a.save: json.dump(res, open(a.save, "w"), indent=1)
sys.exit(1 if bad else 0)
