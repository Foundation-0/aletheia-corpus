#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 || "$1" != --live ]]; then
    printf 'Usage: %s --live\n' "${0##*/}" >&2
    exit 2
fi
if [[ ${CUDA_VISIBLE_DEVICES+x} && -z ${CUDA_VISIBLE_DEVICES} ]]; then
    printf 'CUDA_VISIBLE_DEVICES is empty. Unmask the device before the authorised live run.\n' >&2
    exit 2
fi

here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
guard="$here/../../../../scripts/host_resource_guard.py"
python="$HOME/.venvs/aletheia-gpu/bin/python3"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1
export TRITON_DEFAULT_FP_FUSION=1 CUBLAS_WORKSPACE_CONFIG=:4096:8
export TOKENIZERS_PARALLELISM=false OMP_NUM_THREADS=2
unset TRITON_INTERPRET

exec "$python" -I -B "$guard" --exec --min-mem-gib 12 --require-gpu-idle \
    --max-gpu-mib 50 --timeout-seconds 420 -- "$python" -I -B "$here/eval_dory_v2_nvml.py"
