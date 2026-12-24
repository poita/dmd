#!/bin/sh
# Runs the fuzzers over a range of seeds that changes every day, minimizing
# failing programs, and prints a summary. The fuzzers whose generator, or whose
# cross compiler and qemu, is not installed are left out, and named.
#
# Usage: nightly.sh [COUNT] [extra fuzz.py options]
#   COUNT  seeds per fuzzer (default 300, or no limit with FUZZ_SECONDS)
# Environment: FUZZ_DMD, FUZZ_LDC, FUZZ_CC, FUZZ_CSMITH, FUZZ_YARPGEN, FUZZ_JOBS
#   (default 2), FUZZ_WORK (default $TMPDIR/dmd-fuzz-nightly), FUZZ_SECONDS (each
#   fuzzer starts no more seeds after that time), FUZZ_FROM (the first seed, in
#   place of one that depends on the date)
set -u
here=$(cd "$(dirname "$0")" && pwd)
seconds=${FUZZ_SECONDS:-}
count=${1:-${seconds:+100000}}
count=${count:-300}
[ $# -gt 0 ] && shift
jobs=${FUZZ_JOBS:-2}
work=${FUZZ_WORK:-${TMPDIR:-/tmp}/dmd-fuzz-nightly}
# days since the epoch pick a fresh block of seeds each day
day=$(( $(date +%s) / 86400 ))
from=${FUZZ_FROM:-$(( (day % 10000) * count + 1 ))}
to=$(( from + count - 1 ))
mkdir -p "$work"
log="$work/nightly-$(date +%Y%m%d).log"
status=0

have() {
    for tool in "$@"; do
        if ! command -v "$tool" >/dev/null; then
            echo "left out: $mode, there is no $tool" >>"$log"
            return 1
        fi
    done
}

fuzz() {
    python3 "$here/fuzz.py" "$@" -j "$jobs" --work "$work" ${seconds:+--seconds "$seconds"} >>"$log" 2>&1 || status=1
}

echo "seeds from $from, work $work" | tee "$log"
fuzz abi "$from-$to" "$@"
for mode in prog bounds wide block yarpgen csmith; do
    case $mode in
        yarpgen) have "${FUZZ_YARPGEN:-yarpgen}" || continue ;;
        csmith) have "${FUZZ_CSMITH:-csmith}" || continue ;;
    esac
    fuzz $mode "$from-$to" --minimize "$@"
done
for mode in wide block yarpgen csmith; do
    case $mode in
        yarpgen) have "${FUZZ_YARPGEN:-yarpgen}" || continue ;;
        csmith) have "${FUZZ_CSMITH:-csmith}" || continue ;;
    esac
    have "${FUZZ_ARM64_CC:-aarch64-linux-gnu-gcc}" qemu-aarch64 || continue
    fuzz $mode "$from-$to" --arm64 --minimize "$@"
done
# split compilations against unsplit ones, on a thirtieth as many seeds (ten when time
# is the limit), as each program is compiled some forty times, and some forty more in
# the determinism stress mode; the check reads Mach-O files only
if [ "$(uname)" = Darwin ]; then
    scount=$(( count / 30 > 0 ? count / 30 : 1 ))
    [ -n "$seconds" ] && scount=10
    sfrom=$(( (day % 10000) * scount + 1 ))
    sto=$(( sfrom + scount - 1 ))
    python3 "$here/splitfuzz.py" "$sfrom-$sto" -j "$jobs" --work "$work" --stress 4 >>"$log" 2>&1 || status=1
fi
cat "$log"
echo "log: $log, failures in $work/fail"
exit $status
