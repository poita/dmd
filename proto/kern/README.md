# Backend kernel prototype

A throwaway prototype that measures how fast an optimising x86-64 backend can be when it is built
around flat arrays and a small fixed set of linear passes. It is evidence for the plan
"Omega DMD: one million lines per second, optimised, single-threaded", not production code.

## What it does

`dmd` (with `DMD_IRDUMP=<file>` set, see `compiler/src/dmd/backend/dout.d`) dumps every function's
elem trees just before the optimiser runs, after the backend inliner. `kern` loads the dump and, per function:

1. `kssa.d` builds SSA directly from the trees (Braun et al.), folding constants, hash-consing pure
   operations within a block and forwarding stores to loads as it goes.
2. `kopt.d` computes reverse postorder, dominators and loops, runs global value numbering with
   loop-invariant code motion, then dead code elimination.
3. `kcg.d` fuses compares, addresses and loads into their users, computes one live interval per
   value, allocates registers by linear scan, and emits x86-64 machine code with loop rotation.

`krun.d` maps the code into memory and runs it, so results and run times can be compared with dmd's.

## Results (4 vCPU Xeon 2.3 GHz cloud container, one thread)

| Input | Functions | Input IR nodes | dmd optimiser + codegen | kernel | Speedup |
| --- | --- | --- | --- | --- | --- |
| 200k lines of plain D (`bench/gen.py`) | 19,160 | 1.77 M | 1,818 ms | 82 ms | 22x |
| Phobos `std` (127 files, 317k lines) | 9,439 | 1.36 M | 1,623 ms | 103 ms | 16x |

Generated code, 121 functions of the plain D set that the kernel supports end to end, each called
20,000 times: results identical to dmd's; total run time kernel 110 ms, dmd `-O -release -inline`
133 ms, LDC `-O2` 105 ms, dmd without `-O` 269 ms.

Not supported (counted, and compiled through an "opaque" fallback that is not runnable): exceptions,
aggregates over 16 bytes by value, vectors, bit fields, 80-bit reals, jump tables, memory-passed arguments.
13% of the plain D functions and 29% of the Phobos functions touch one of these.

## Reproducing

```
make -C compiler/src -f posix.mak ...            # build dmd as usual
DMD_IRDUMP=/tmp/x.ir dmd -O -release -inline -c -j=1 files...   # dump
DMD_BSTAT=1 dmd -O ...                            # print dmd's own optimiser/codegen time and node counts
ldc2 -O3 -release -boundscheck=off -mcpu=native -of=kern kmain.d kir.d kssa.d kopt.d kcg.d kprint.d krun.d
./kern /tmp/x.ir 5            # best of 5, per-stage cycle counts
./kern /tmp/x.ir runswap      # execute the supported test functions, print results (compare with bench/refmain.d)
./kern /tmp/x.ir bench        # time them (compare with bench/refbench.d)
```

`check.sh` and the scripts in `bench/` contain the absolute paths of the machine they were written on.

## Front end experiment (`kfront.d`)

`kfront` is a lexer, a declaration pass and a single-pass body compiler for the subset of D that `bench/gen.py`
generates. It types each expression as it parses it and emits SSA straight into the kernel: there is no syntax
tree for function bodies and nothing is allocated per node.

```
ldc2 -O3 -release -boundscheck=off -mcpu=native -of=kfront kfront.d kir.d kssa.d kopt.d kcg.d kprint.d krun.d
./kfront m*.d            # source to machine code, with per-stage cycle counts
./kfront --fe m*.d       # stop after SSA construction (the equivalent of dmd -o- plus lowering)
./kfront m0.d --run      # execute and print results in the format of bench/refmain.d
```

On the container, 1M lines (200 modules, 78,938 functions): 0.283 s to machine code, 3.5M lines/s; 0.147 s to SSA.
dmd takes 2.2 s for `-o-` and 13.5 s for `-O` on the same input. All 159 test functions return dmd's results, and
their code runs a geometric mean of 9% faster than dmd `-O -release -inline` without any inlining.
It writes no object file and does none of the checks a full front end does beyond typing the subset.
