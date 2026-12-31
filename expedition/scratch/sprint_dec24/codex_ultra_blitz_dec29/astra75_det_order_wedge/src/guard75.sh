#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 HF_HUB_DISABLE_PROGRESS_BARS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=2
export PYTHONDONTWRITEBYTECODE=1
if [[ $# == 1 && $1 == --dry-run ]]; then
    export CUDA_VISIBLE_DEVICES=""
    exec "$py" -I -B src/run_gpu75.py --dry
fi
if [[ $# != 1 || $1 != --gpu ]]; then
    echo 'Choose --dry-run (CPU) or --gpu (guarded Phase 2 only)' >&2
    exit 2
fi
test ! -e phase2
sha256sum -c PREREGISTRATION_GPU75.sha256
sha256sum -c SHA256SUMS.txt
test -f DRY_RUN.json
export CUDA_VISIBLE_DEVICES=0 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export NVIDIA_TF32_OVERRIDE=0 PYTHONUNBUFFERED=1
export TMPDIR="$PWD/.cache/tmp" CUDA_CACHE_PATH="$PWD/.cache/cuda"
export TRITON_CACHE_DIR="$PWD/.cache/triton" TORCHINDUCTOR_CACHE_DIR="$PWD/.cache/torch"
mkdir -p "$TMPDIR"
exec python3 -I -B "$guard" --exec --min-mem-gib 10 --require-gpu-idle --max-gpu-mib 50 \
    --json --wait-seconds 600 --timeout-seconds 1800 -- "$py" -I -B src/run_gpu75.py --guarded
