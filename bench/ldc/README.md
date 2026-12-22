# Run-time comparison with LDC

29 small programs, each with a `setup` and a `kernel` that returns a checksum, compiled by both compilers and
run side by side. They cover float loops, small matrices, sorting, hashing, compression, big integers, string
and JSON scanning, interpreters, trees and std.algorithm ranges. Everything runs on one Linux x86-64 machine;
AArch64 code runs under QEMU, where only instruction counts mean something.

    bench/ldc/run.py --dmd generated/linux/release/64/dmd --ldc ldc2 --qemu DIR

- `--arch x64` or `arm64`, `--only a,b`: a part of it. `--no-time`: instruction counts only (stable to 0.1%, unlike
  times on a shared machine). `--ms`: time per measurement.
- `--save f`, `--base f`: write the numbers, and compare odmd's instruction counts with an earlier run.
- A checksum that differs from LDC's prints `WRONG RESULT`.
- DIR has `qemu-x86_64`, `qemu-aarch64` and `insncount.so`, built from `insncount.c` (see there). With the plugin's
  `hot=N` it lists the hottest blocks, which is where to look for a gap. Without `--qemu` only times are measured.

Flags: odmd `-O -release -inline -betterC`, with the kernel backend (`DMD_KERN=1`, unless set); LDC `-O3 -release
-betterC -fp-contract=off`. odmd never fuses multiply and add, and results have to match.

`src/bench.d` has the timing loop and the generator of random input. A new program needs `extern(C) void setup()`
and `extern(C) ulong kernel()`, and appears by itself.
