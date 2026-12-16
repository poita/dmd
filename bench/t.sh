#!/bin/bash
# usage: t.sh label cmd...   prints wall/user/sys/maxrss
label=$1; shift
python3 - "$label" "$@" <<'PY'
import sys,os,time,resource,subprocess
label=sys.argv[1]; t=time.time()
p=subprocess.run(sys.argv[2:],stdout=subprocess.DEVNULL)
w=time.time()-t; r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"{label}: wall {w:.2f} user {r.ru_utime:.2f} sys {r.ru_stime:.2f} rss {r.ru_maxrss//1024} MB minflt {r.ru_minflt} rc {p.returncode}")
PY
