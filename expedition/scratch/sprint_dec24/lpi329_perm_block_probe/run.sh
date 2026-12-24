#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export HF_HUB_OFFLINE=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
PY=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
GUARD=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/hardening_stage/host_resource_guard.py
run_guarded() {
    "$PY" -I -B "$GUARD" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 240 -- "$PY" -I -B probe_perm_blocks.py "$@"
    sleep 1
    nvidia-smi --query-gpu=memory.used,temperature.gpu --format=csv,noheader,nounits | tee "$1${2:-}.post"
    awk -F, '$1 >= 50 || $2 >= 70 {exit 1} END {if (NR != 1) exit 1}' "$1${2:-}.post"
}
run_guarded "$@"
