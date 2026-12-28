#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=2 CUDA_CACHE_PATH="$PWD/build/cache" TMPDIR="$PWD/build" TOKENIZERS_PARALLELISM=false
export SMALL_CACHE=$(echo "$HOME"/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/*)
export LARGE_CACHE=$(echo "$HOME"/.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/*)
for stage in "$@"; do
PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 OMP_NUM_THREADS=2 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B supervisor.py "$stage"
done
