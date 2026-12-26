#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$SCRIPT_DIR/gpu_bench_hodge_attention.py" "$@"
