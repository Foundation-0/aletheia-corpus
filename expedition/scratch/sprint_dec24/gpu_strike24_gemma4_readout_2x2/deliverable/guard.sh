#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=2
root="$HOME/.cache/gemma-e4b-strike24"
export TMPDIR="$root" TRITON_CACHE_DIR="$root/triton" CUDA_CACHE_PATH="$root/cuda" TORCHINDUCTOR_CACHE_DIR="$root/inductor"
time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -u launch.py "$@"
for i in {1..20}; do
    used=$(nvidia-smi -i 0 --query-gpu=memory.used --format=csv,noheader,nounits)
    if [[ "$used" =~ ^[0-9]+$ ]] && (( used < 50 )); then
        echo "$used" > "results/$1.gpu_mib"
        exit 0
    fi
    sleep 1
done
exit 1
