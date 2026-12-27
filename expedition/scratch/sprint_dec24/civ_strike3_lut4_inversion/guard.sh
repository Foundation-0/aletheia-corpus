#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0
export TRITON_DEFAULT_FP_FUSION=1 OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=1 CUBLAS_WORKSPACE_CONFIG=:4096:8 TOKENIZERS_PARALLELISM=false
unset TRITON_INTERPRET
mkdir -p /tmp/lut4_inversion_bench
flags=(-I -B)
case "${MODE:-base}" in opt) flags+=(-O);; warn) flags+=(-W error);; base) ;; *) exit 2;; esac
status=0
python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- "$HOME/.venvs/aletheia-gpu/bin/python" "${flags[@]}" -u "$@" || status=$?
sleep 1
mib=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
echo "$* ${MODE:-base} rc=$status board_MiB=$mib" >> teardown.log
[[ $mib =~ ^[0-9]+$ && $mib -lt 50 ]]
exit "$status"
