#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=2
P="$HOME/.venvs/aletheia-gpu/bin/python3"
G="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
worker=worker.sh
if [[ $1 == suite ]]; then worker=suite.sh; shift; fi
exec "$P" -I -B "$G" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 14400 --wait-seconds 1800 -- bash "$worker" "$@"
