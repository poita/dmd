#!/bin/bash
# Compile-speed benchmarks. Usage: bench/run.sh <dmd> <druntime dir> <phobos dir> [workdir]
# Prints wall time and lines per second for the frontend only (-o-), an unoptimised and an optimised build,
# always on one thread (-j=1), for 1M lines of generated plain D and for Phobos std.
set -e
DMD=$1; DRT=$2; PH=$3; W=${4:-/tmp/dmd-bench}
here=$(cd "$(dirname "$0")" && pwd)
FLAGS="-conf= -I$DRT/import -I$PH -preview=dip1000 -preview=dtorfields -j=1"
mkdir -p $W/s1m
[ -f $W/s1m/m0.d ] || python3 $here/gen.py 1000000 200 $W/s1m >/dev/null
t() { # label lines cmd...
    local label=$1 lines=$2; shift 2
    local best=999999
    for i in 1 2 3; do
        local s=$(date +%s%N); "$@" >/dev/null 2>$W/err.txt || { echo "$label: FAILED"; tail -3 $W/err.txt; return; }
        local e=$(( ($(date +%s%N) - s) / 1000000 )); [ $e -lt $best ] && best=$e
    done
    echo "$label: $best ms, $(( lines * 1000 / best )) lines/s"
}
cd $W/s1m
L=$(cat m*.d | wc -l)
t "plain 1M frontend (-o-)" $L $DMD $FLAGS -o- m*.d
t "plain 1M unoptimised   " $L $DMD $FLAGS -c -of=$W/s.o m*.d
t "plain 1M -O            " $L $DMD $FLAGS -O -release -inline -c -of=$W/s.o m*.d
cd $PH
L=$(cat $(cat $here/phobos-std.txt) | wc -l)
t "phobos std frontend    " $L $DMD $FLAGS -o- $(cat $here/phobos-std.txt)
t "phobos std -O          " $L $DMD $FLAGS -O -release -inline -c -of=$W/p.o $(cat $here/phobos-std.txt)
