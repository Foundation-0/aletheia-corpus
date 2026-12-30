#!/bin/bash
set -eu
cd -- "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 TMPDIR="$PWD"
ulimit -c 0
exec 9<.
flock 9
python3 -I -B - <<'PY'
import os, resource, subprocess, sys
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
guard = os.path.expanduser("~/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py")
def guarded(*args):
    p = subprocess.run(["python3","-I","-B",guard,"--exec","--pool","lean","--min-mem-gib","8","--timeout-seconds","600","--","lean",*args],stdout=subprocess.PIPE)
    sys.stdout.buffer.write(p.stdout)
    if p.returncode:
        sys.exit(p.returncode)
    return p.stdout
guarded("-j1","-M","1500","-DwarningAsError=true","UniversalPositivityDual.lean")
print("toolchain",os.environ["ELAN_TOOLCHAIN"])
print("options -j1 -M 1500 -DwarningAsError=true")
print("max child RSS in KiB",resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
print("kernel check passed")
PY
