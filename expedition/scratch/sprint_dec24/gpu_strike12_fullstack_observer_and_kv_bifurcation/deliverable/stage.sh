#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/results"
export CUDA_VISIBLE_DEVICES=0 OPENBLAS_NUM_THREADS=1 TOKENIZERS_PARALLELISM=false PYTHONUNBUFFERED=1 TRITON_DEFAULT_FP_FUSION=1
export PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3" GPU_SMI="$(command -v nvidia-smi)"
export HF_HUB_CACHE="$HOME/.cache/huggingface/hub"
export HYBRID_ROOT="$HOME/hf-releases/dory-2.0-4b-spheremap-v4-lut4" HYBRID_RUNTIME=dory_lut4_v4
export NVML_MODULE="${NVML_MODULE:-$HOME/.cache/uv/archive-v0/X8UZq4GYaYf9MKdl/pynvml.py}"
export BLOCK_CACHE="$(mktemp -d)"
trap 'rmdir "$BLOCK_CACHE/hybrid" "$BLOCK_CACHE" 2>/dev/null || true' EXIT
unset TRITON_INTERPRET
test ! -e "$1.nvml.json"
rc=0
HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ../src/launch.py "$1" || rc=$?
for attempt in {1..20}; do
    sleep 1
    read -r mib util < <(nvidia-smi --id=0 --query-gpu=memory.used,utilization.gpu --format=csv,noheader,nounits | tr -d ,)
    if (( mib < 50 && util == 0 )); then
        echo "post-exit $mib MiB $util %"
        if (( rc == 0 )); then echo "$mib $util" > "$1.idle"; fi
        exit "$rc"
    fi
done
exit 1
