# Compile-speed benchmarks

`run.sh <dmd> <druntime> <phobos>` times the compiler on one thread on two inputs:

- 1M lines of generated plain D (`gen.py`, fixed seed; `gen3.py` writes the same program as C or Go for other compilers).
- Phobos `std` (`phobos-std.txt`, 127 files).

`DMD_BSTAT=1` makes the compiler print the time spent in the optimiser and code generator and the number
of IR nodes they handled. whiteout is the third benchmark; its response files are kept outside this repository.

Baseline, omega-d 9085795, 2.3 GHz Xeon container: plain 1M `-o-` 2.35 s, unoptimised 5.43 s, `-O` 14.3 s;
Phobos `-o-` 1.0 s, `-O` 3.6 s.
