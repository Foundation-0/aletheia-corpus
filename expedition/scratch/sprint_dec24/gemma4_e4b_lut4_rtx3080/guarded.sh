#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TRITON_DEFAULT_FP_FUSION=1 CUBLAS_WORKSPACE_CONFIG=:4096:8 PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 TOKENIZERS_PARALLELISM=false
unset TRITON_INTERPRET
job="$1-$2"
v="$HOME/.venvs/aletheia-gpu/bin/python3"
nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits > "$job.before"
rc=0
"$v" -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 --wait-seconds 1800 --timeout-seconds 14400 -- "$v" -I -B -u launch.py "$@" > "$job.log" 2>&1 || rc=$?
tail -12 "$job.log"
sleep 1
mib=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
echo "post-exit $mib MiB"
echo "$mib" > "$job.mib"
[[ $mib =~ ^[0-9]+$ && $mib -lt 50 ]]
grep -q '^post_cleanup_allocated_bytes 0$' "$job.log" || exit 1
exit "$rc"
