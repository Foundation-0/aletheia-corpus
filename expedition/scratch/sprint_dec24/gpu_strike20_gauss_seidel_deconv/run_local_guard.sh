#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHON_BIN=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
export LFM3_BASE_MODEL=[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--LiquidAI--LFM3-1.7B/snapshots/f72dfe953f534820b0cbbbff63b003fd2d43ced5
export CORPUS_CACHE_DIR=[REDACTED_SECRET:unix_home_path]/.cache/strike18-lfm3
export WORK_CACHE_DIR=[REDACTED_SECRET:unix_home_path]/.cache/lfm3-gs20
export M2_REFERENCE=[REDACTED_SECRET:unix_home_path]/hf-releases/.strike19-work/M2.safetensors
export RELEASE_DIR=[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=2
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 900 -- bash -eu -c '
  rc=0
  "$@" || rc=$?
  used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits --id=0)
  echo "post_exit_mib=$used"
  test "$used" -lt 50
  exit "$rc"
' local "$PYTHON_BIN" -I -B -u "$@"
