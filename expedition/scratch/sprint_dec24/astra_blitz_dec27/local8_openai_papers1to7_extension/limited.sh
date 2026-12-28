#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=2 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 LEAN_NUM_THREADS=1 TMPDIR="$PWD"
cpus=$(python3 -I -B -c 'import os; print(",".join(map(str,sorted(os.sched_getaffinity(0))[:2])))')
systemd-run --user --scope --quiet -p MemoryMax=480M -p MemorySwapMax=0 -p CPUQuota=200% taskset -c "$cpus" bash -c '
set -eu
d=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
echo "Peak accounting in bytes for this transient scope"
cat "$d/memory.max" "$d/memory.swap.max" "$d/cpu.max"
grep Cpus_allowed_list /proc/self/status
"$@"
echo "Scope peak bytes"
cat "$d/memory.peak" "$d/memory.events"
' bash "$@"
