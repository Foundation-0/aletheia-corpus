#!/usr/bin/env bash
set -euo pipefail
export PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3"
export TOKENIZERS_PARALLELISM=false OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2
export PYTORCH_ALLOC_CONF=expandable_segments:True
time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$@"
sleep 1
mib=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
echo "post-exit $mib MiB"
[[ $mib =~ ^[0-9]+$ && $mib -lt 50 ]]
