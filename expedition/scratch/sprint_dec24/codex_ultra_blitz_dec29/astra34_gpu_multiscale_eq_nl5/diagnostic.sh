#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=2 PYTHONUNBUFFERED=1 NVIDIA_TF32_OVERRIDE=0
export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TRITON_DEFAULT_FP_FUSION=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guard="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
mkdir -p diag
for mode in "$@"; do
  if [[ $mode == workspace ]]; then export CUBLAS_WORKSPACE_CONFIG=:4096:8; else unset CUBLAS_WORKSPACE_CONFIG; fi
  used(){ nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits; }
  test ! -e "diag/$mode.json"
  used | tee "diag/$mode.pre"
  test "$(cat "diag/$mode.pre")" -lt 50
  script=diagnose.py; if [[ $mode == dev ]]; then script=develop.py; sha256sum -c DEVELOPMENT.sha256; fi
  "$py" -I -B "$guard" --exec --min-mem-gib 10 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds 2400 -- "$py" -I -B "$script" "$mode" 2>&1 | tee "diag/$mode.log"
  for k in {1..60}; do if (( $(used) < 50 )); then break; fi; sleep .25; done
  used | tee "diag/$mode.post"
  test "$(cat "diag/$mode.post")" -lt 50
done
