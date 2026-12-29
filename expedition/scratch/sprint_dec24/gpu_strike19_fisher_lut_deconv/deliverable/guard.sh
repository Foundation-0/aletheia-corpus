#!/bin/bash
set -eu
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=2
cd "$(dirname "$0")"
p="$HOME/.venvs/aletheia-gpu/bin/python3"
for attempt in {0..6}; do
    "$p" -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" \
      --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- \
      bash -eu -c '
        result=0
        "$@" || result=$?
        used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits --id=0)
        echo "post_exit_mib=$used"
        test "$used" -lt 50
        exit "$result"
      ' guarded "$p" -I -B -u "$@" && exit 0
    rc=$?
    if [[ $rc != 2 || $attempt == 6 ]]; then exit "$rc"; fi
    sleep 30
done
