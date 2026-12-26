#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export TRITON_CACHE_DIR=/tmp/triton_dory_v2 TOKENIZERS_PARALLELISM=false
p="$HOME/.venvs/aletheia-gpu/bin/python3"
g="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
"$p" -I -B "$g" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 --wait-seconds 7200 -- "$p" -I -B "$@"
for i in {1..15}; do
    used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits -i 0)
    if ((used < 50)); then echo "EXIT_VRAM_MIB=$used"; exit 0; fi
    sleep 1
done
exit 1
