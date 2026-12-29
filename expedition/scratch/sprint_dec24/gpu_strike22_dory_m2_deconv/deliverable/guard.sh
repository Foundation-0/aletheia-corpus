#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 TOKENIZERS_PARALLELISM=false TRITON_DEFAULT_FP_FUSION=1
export TMPDIR="$WORK" TRITON_CACHE_DIR="$WORK/triton" TORCHINDUCTOR_CACHE_DIR="$WORK/torch" CUDA_CACHE_PATH="$WORK/cuda"
unset TRITON_INTERPRET
rc=0
python3 -I -B "$GUARD" --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 720 -- "$PYTHON" -I -B driver.py "$@" || rc=$?
for attempt in {1..20}; do
 sleep 1
 used=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
 if [[ "$used" =~ ^[0-9]+$ ]] && ((used < 50)); then
    echo "post-exit $used MiB"
    if ((rc == 0)); then echo "$used" > "results/$1.post_exit_mib"; fi
    exit "$rc"
 fi
done
exit 1
