#!/bin/bash
# build both variants, validate against dmd's results, then benchmark the generated code
cd /home/user/proto/kern; export PATH=/home/user/tools/ldc2-1.42.0-linux-x86_64/bin:$PATH
S="kmain.d kir.d kssa.d kopt.d kcg.d kprint.d krun.d"
ldc2 -g -O1 -of=kern_dbg $S 2>&1 | head -20 || exit 1
ldc2 -O3 -release -boundscheck=off -mcpu=native -of=kern $S || exit 1
./kern_dbg /tmp/val.ir runswap > /tmp/val_k.txt; python3 /tmp/cmp.py /tmp/val_k.txt
./kern /tmp/val.ir runswap > /tmp/val_k3.txt; python3 /tmp/cmp.py /tmp/val_k3.txt | head -1
./kern /tmp/val.ir bench > /tmp/b_k.txt; python3 /tmp/bcmp.py dmd ldc
