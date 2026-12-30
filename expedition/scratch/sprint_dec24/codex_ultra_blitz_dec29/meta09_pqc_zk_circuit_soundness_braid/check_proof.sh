#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""
export TMPDIR="$PWD" ELAN_TOOLCHAIN="leanprover/lean4:v4.37.1"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"
cpu=$(python3 -I -B -c 'import os; print(min(os.sched_getaffinity(0)))')
exec taskset -c "$cpu" python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 600 -- lean -j1 -M 1500 -DwarningAsError=true CryptoCircuitSoundness.lean
