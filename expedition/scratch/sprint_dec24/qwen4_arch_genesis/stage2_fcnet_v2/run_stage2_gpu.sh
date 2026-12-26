#!/usr/bin/env bash
set -euo pipefail

# Stage-2 RTX 3080 Falsification Runner for FC-Net v2 (Post-Blinded-R1 Hardened, B13 Enforced)
# Guarded via host_resource_guard.py (heavy pool, GPU idle, strict <=40 min / 2400s timeout).
# DO NOT RUN until blinded R2 re-audit passes & GPU slot is cleared!

export HF_HUB_OFFLINE=1
export TRANSFORMERS_OFFLINE=1
export PYTHONNOUSERSITE=1
export PYTHONDONTWRITEBYTECODE=1
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
GUARD="$HOME/Projects/expedition/scripts/host_resource_guard.py"
OUT_JSON="${1:-$SCRIPT_DIR/stage2_gpu_results.json}"

# B13 Fix: Select target physical GPU cleanly (honoring first entry of CUDA_VISIBLE_DEVICES if set, else 0)
GPU_ID="${CUDA_VISIBLE_DEVICES:-0}"
GPU_ID="${GPU_ID%%,*}"
if [ -z "${GPU_ID}" ]; then
  echo "ERROR: CUDA_VISIBLE_DEVICES is empty; cannot run GPU Stage-2" >&2
  exit 1
fi

# B13 Fix: Verify output path writability BEFORE acquiring GPU or running training!
OUT_DIR="$(dirname "${OUT_JSON}")"
mkdir -p "${OUT_DIR}"
PROBE_FILE="${OUT_JSON}.sh_write_probe.$$"
if ! : > "${PROBE_FILE}" 2>/dev/null; then
  echo "ERROR: Output path not writable: ${OUT_JSON}" >&2
  exit 1
fi
rm -f "${PROBE_FILE}"

RUN_RC=0
FINAL_RC=0

post_exit_vram_guard() {
  local trap_rc=$?
  local eff_rc="${RUN_RC}"
  if [ "${eff_rc}" -eq 0 ] && [ "${trap_rc}" -ne 0 ]; then
    eff_rc="${trap_rc}"
  fi

  # B13 Fix: Bounded (timeout 15s) selected-GPU post-exit VRAM check ALWAYS runs (even after OOM/timeout!)
  if ! command -v nvidia-smi >/dev/null 2>&1; then
    echo "ERROR: nvidia-smi not found; cannot verify post-exit VRAM < 50 MiB (fail-closed B13)" >&2
    exit 1
  fi
  local exit_vram=""
  if ! exit_vram="$(timeout 15 nvidia-smi --id="${GPU_ID}" --query-gpu=memory.used --format=csv,noheader,nounits 2>/dev/null | head -n 1 | tr -d '[:space:]')"; then
    echo "ERROR: Timed out or failed querying nvidia-smi --id=${GPU_ID} (fail-closed B13)" >&2
    exit 1
  fi
  if ! [[ "${exit_vram}" =~ ^[0-9]+$ ]]; then
    echo "ERROR: Invalid EXIT_VRAM_MIB from nvidia-smi --id=${GPU_ID}: '${exit_vram}'" >&2
    exit 1
  fi
  echo "POST_EXIT_GPU_ID=${GPU_ID} POST_EXIT_VRAM_MIB=${exit_vram}"

  # B13 Fix: Finalize JSON kill-gate verdict ONLY AFTER physical post-exit VRAM is observed!
  if [ -f "${OUT_JSON}" ]; then
    local fin_rc=0
    CUDA_VISIBLE_DEVICES="" "$PY" -I -B "$SCRIPT_DIR/train_and_falsify_stage2.py" \
      --finalize-post-exit-vram "${exit_vram}" \
      --out-json "${OUT_JSON}" || fin_rc=$?
    if [ "${fin_rc}" -eq 1 ]; then
      eff_rc=1
    elif [ "${eff_rc}" -eq 0 ] && [ "${fin_rc}" -ne 0 ]; then
      eff_rc="${fin_rc}"
    fi
  fi

  if [ "${exit_vram}" -ge 50 ]; then
    echo "ERROR: Post-exit VRAM leak detected on GPU ${GPU_ID} (${exit_vram} MiB >= 50 MiB)" >&2
    exit 1
  fi
  exit "${eff_rc}"
}

trap post_exit_vram_guard EXIT

"$PY" -I -B "$GUARD" \
  --exec \
  --pool heavy \
  --require-gpu-idle \
  --min-mem-gib 12 \
  --timeout-seconds 2400 \
  -- "$PY" -I -B "$SCRIPT_DIR/train_and_falsify_stage2.py" \
     --run-gpu \
     --arms "llama,qwen4_mini,fc_static_deep,fc_v2_no_comp,fc_net_v2" \
     --seeds "370,371" \
     --batch-size 16 \
     --seq-len 256 \
     --same-data-examples 2048 \
     --eq-work-llama-examples 6176 \
     --slot-seconds 140 \
     --out-json "$OUT_JSON" || RUN_RC=$?
