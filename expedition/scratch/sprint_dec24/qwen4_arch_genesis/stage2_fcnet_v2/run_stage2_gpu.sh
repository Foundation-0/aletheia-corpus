#!/usr/bin/env bash
set -euo pipefail

# Stage-2 RTX 3080 Falsification Runner for FC-Net v2 (Post-Blinded-R2 Hardened, R2-10/R2-11)
# Guarded via host_resource_guard.py (heavy pool, GPU idle, strict <=40 min / 2400s timeout).
# DO NOT RUN until blinded R3 final gate passes & GPU slot is cleared!

export HF_HUB_OFFLINE=1
export TRANSFORMERS_OFFLINE=1
export PYTHONNOUSERSITE=1
export PYTHONDONTWRITEBYTECODE=1
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
GUARD="$HOME/Projects/expedition/scripts/host_resource_guard.py"
OUT_JSON="${1:-$SCRIPT_DIR/stage2_gpu_results.json}"
EXPECTED_SEEDS="370,371"

# R2-11 Fix: Distinguish unset vs explicitly empty CUDA_VISIBLE_DEVICES BEFORE defaulting to GPU 0!
if [ "${CUDA_VISIBLE_DEVICES+set}" = "set" ]; then
  GPU_ID="${CUDA_VISIBLE_DEVICES%%,*}"
else
  GPU_ID="0"
fi
if [ -z "${GPU_ID}" ]; then
  echo "ERROR: CUDA_VISIBLE_DEVICES is explicitly empty; refusing GPU launch (R2-11)" >&2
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

# R2-11 Fix: Bind results strictly to this unique RUN_ID & clear any stale prior JSON!
RUN_ID="stage2-$(date -u +%Y%m%dT%H%M%SZ)-$$-${RANDOM}"
rm -f "${OUT_JSON}"
RUN_RC=0

post_exit_vram_guard() {
  local trap_rc=$?
  local eff_rc="${RUN_RC}"
  if [ "${eff_rc}" -eq 0 ] && [ "${trap_rc}" -ne 0 ]; then
    eff_rc="${trap_rc}"
  fi

  # R2-11 Fix: Bounded (timeout 15s) selected-GPU post-exit VRAM check ALWAYS runs!
  if ! command -v nvidia-smi >/dev/null 2>&1; then
    echo "ERROR: nvidia-smi not found; cannot verify post-exit VRAM < 50 MiB (fail-closed R2-11)" >&2
    exit 1
  fi
  local exit_vram=""
  if ! exit_vram="$(timeout -k 5 15 nvidia-smi --id="${GPU_ID}" --query-gpu=memory.used --format=csv,noheader,nounits 2>/dev/null | head -n 1 | tr -d '[:space:]')"; then
    echo "ERROR: Timed out or failed querying nvidia-smi --id=${GPU_ID} (fail-closed R2-11)" >&2
    exit 1
  fi
  if ! [[ "${exit_vram}" =~ ^[0-9]+$ ]]; then
    echo "ERROR: Invalid EXIT_VRAM_MIB from nvidia-smi --id=${GPU_ID}: '${exit_vram}'" >&2
    exit 1
  fi
  echo "POST_EXIT_RUN_ID=${RUN_ID} POST_EXIT_GPU_ID=${GPU_ID} POST_EXIT_VRAM_MIB=${exit_vram}"

  # R2-11 Fix: Missing output JSON MUST fail non-zero! Bounded (timeout 30s) finalizer checks
  # run_id, expected_seeds, guarded run_rc, and post_exit_vram_mib < 50 before writing verdict!
  if [ ! -f "${OUT_JSON}" ]; then
    echo "ERROR: Expected results JSON missing after run: ${OUT_JSON} (fail-closed R2-11)" >&2
    exit 1
  fi
  local fin_rc=0
  timeout -k 5 30 env CUDA_VISIBLE_DEVICES="" "$PY" -I -B "$SCRIPT_DIR/train_and_falsify_stage2.py" \
    --finalize-post-exit-vram "${exit_vram}" \
    --run-id "${RUN_ID}" \
    --run-rc "${eff_rc}" \
    --expected-seeds "${EXPECTED_SEEDS}" \
    --out-json "${OUT_JSON}" || fin_rc=$?

  if [ "${exit_vram}" -ge 50 ]; then
    echo "ERROR: Post-exit VRAM leak detected on GPU ${GPU_ID} (${exit_vram} MiB >= 50 MiB)" >&2
    exit 1
  fi
  if [ "${fin_rc}" -ne 0 ] && [ "${fin_rc}" -ne 2 ]; then
    exit 1
  fi
  if [ "${eff_rc}" -ne 0 ]; then
    exit "${eff_rc}"
  fi
  exit "${fin_rc}"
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
     --run-id "${RUN_ID}" \
     --arms "llama,qwen4_mini,fc_static_deep,fc_v2_no_comp,fc_net_v2" \
     --seeds "${EXPECTED_SEEDS}" \
     --batch-size 16 \
     --seq-len 256 \
     --same-data-examples 2048 \
     --eq-work-llama-examples 6176 \
     --slot-seconds 140 \
     --out-json "$OUT_JSON" || RUN_RC=$?
