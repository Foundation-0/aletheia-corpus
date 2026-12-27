#!/bin/bash
set -eu
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 OMP_NUM_THREADS=6 OPENBLAS_NUM_THREADS=4 TOKENIZERS_PARALLELISM=false
exec python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- "$@"
