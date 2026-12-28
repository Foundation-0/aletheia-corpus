#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True OMP_NUM_THREADS=2
export OPENBLAS_NUM_THREADS=2
P=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
G=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py
case "$1" in
  A|B) script="$1.py" ;;
  *) exit 2 ;;
esac
export TRITON_CACHE_DIR="$(mktemp -d "$PWD/.jit.XXXXXXXX")"
export CUDA_CACHE_PATH="$TRITON_CACHE_DIR/driver" TORCHINDUCTOR_CACHE_DIR="$TRITON_CACHE_DIR/inductor"
trap 'rm -rf -- "$TRITON_CACHE_DIR"' EXIT
rc=0
"$P" -I -B "$G" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$P" -I -B "$script" || rc=$?
for i in {1..10}; do
    used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits -i 0)
    if [[ $used =~ ^[0-9]+$ ]] && ((used<50)); then
        echo "$used" | tee "$1.teardown_mib.txt"
        exit "$rc"
    fi
    sleep 1
done
exit 1
