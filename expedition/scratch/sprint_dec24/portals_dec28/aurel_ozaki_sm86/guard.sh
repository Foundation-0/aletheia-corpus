#!/bin/bash
set -eu
export TMPDIR="$PWD/work" CUDA_CACHE_PATH="$PWD/work/cache" PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=2
p="$HOME/.venvs/aletheia-gpu/bin/python3"
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 600 -- "$p" -I -B monitor.py "$@"
