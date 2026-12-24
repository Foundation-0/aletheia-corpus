#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True OMP_NUM_THREADS=3 TRITON_DEFAULT_FP_FUSION=1
sha256sum -c manifest_b.sha256
sha256sum -c freeze.sha256
test ! -e replay_crystalline_s1.json
test ! -e worker.json
exec python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 2700 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B monitor.py
