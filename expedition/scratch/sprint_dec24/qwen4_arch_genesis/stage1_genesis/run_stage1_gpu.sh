#!/usr/bin/env bash
set -euo pipefail

# Stage-1 RTX 3080 Falsification Runner for FC-Net v1 (LPI-370 Round 2, Post-Audit Clean)
# Guarded via host_resource_guard.py (heavy pool, GPU idle, strict <=40 min / 2400s timeout - B11 fix).
# DO NOT RUN until GPU is free & Dory 2.0-4B CrystalSpec v2 / Door 2 finish!

export HF_HUB_OFFLINE=1
export TRANSFORMERS_OFFLINE=1
export PYTHONNOUSERSITE=1
export PYTHONDONTWRITEBYTECODE=1
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
GUARD="$HOME/Projects/expedition/scripts/host_resource_guard.py"
OUT_JSON="${1:-$SCRIPT_DIR/stage1_gpu_results.json}"

"$PY" -I -B "$GUARD" \
  --exec \
  --pool heavy \
  --require-gpu-idle \
  --min-mem-gib 12 \
  --timeout-seconds 2400 \
  -- "$PY" -I -B "$SCRIPT_DIR/train_and_falsify_stage1.py" \
     --run-gpu \
     --arms "llama,qwen4_mini,fc_net,fc_rigid,fc_k1,fc_static" \
     --seeds "370,371" \
     --batch-size 16 \
     --seq-len 256 \
     --base-examples 2048 \
     --slot-seconds 140 \
     --out-json "$OUT_JSON"

# B10 Fix: Fail loudly if nvidia-smi is unavailable, non-numeric, or EXIT_VRAM_MIB >= 50 MiB!
if ! command -v nvidia-smi >/dev/null 2>&1; then
  echo "ERROR: nvidia-smi not found; cannot verify post-exit VRAM < 50 MiB (fail-closed B10)" >&2
  exit 1
fi
EXIT_VRAM_MIB="$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits | head -n 1 | tr -d '[:space:]')"
if ! [[ "${EXIT_VRAM_MIB}" =~ ^[0-9]+$ ]]; then
  echo "ERROR: Invalid EXIT_VRAM_MIB output from nvidia-smi: '${EXIT_VRAM_MIB}'" >&2
  exit 1
fi
echo "POST_EXIT_VRAM_MIB=${EXIT_VRAM_MIB}"
if [ "${EXIT_VRAM_MIB}" -ge 50 ]; then
  echo "ERROR: Post-exit VRAM leak detected (${EXIT_VRAM_MIB} MiB >= 50 MiB)" >&2
  exit 1
fi
