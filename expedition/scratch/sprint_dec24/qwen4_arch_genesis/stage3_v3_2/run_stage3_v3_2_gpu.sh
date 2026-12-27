#!/usr/bin/env bash
set -euo pipefail

# Stage-3 v3.2 GPU Falsification Runner for FC-Static-Deep v3.2 (Pre-Norm + Sqrt-Token CE + Fused BF16 ALiBi + Hybrid Cluster)
# DO NOT RUN until blinded pre-GPU audit PASSES and GPU slot is cleared!

export HF_HUB_OFFLINE=1
export TRANSFORMERS_OFFLINE=1
export PYTHONNOUSERSITE=1
export PYTHONDONTWRITEBYTECODE=1
export PYTORCH_ALLOC_CONF=expandable_segments:True
export TRITON_DEFAULT_FP_FUSION=1
# Mandatory Dory 2.0 / Automodel#5448 Hopper guard (safe no-op on sm_86, prevents H100/H200 TileLang hangs!)
export FLA_TILELANG=0

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
GUARD="$HOME/Projects/expedition/scripts/host_resource_guard.py"
OUT_DIR_DEFAULT="${STAGE3_OUT_DIR:-$SCRIPT_DIR}"
OUT_JSON="${1:-$OUT_DIR_DEFAULT/stage3_v3_2_gpu_results.json}"
EXPECTED_SEEDS="370,371"
PASS_REPORT="${STAGE3_PASS_REPORT:-}"

# R2-11: Distinguish unset vs explicitly empty CUDA_VISIBLE_DEVICES BEFORE defaulting to GPU 0!
if [ "${CUDA_VISIBLE_DEVICES+set}" = "set" ]; then
  GPU_ID="${CUDA_VISIBLE_DEVICES%%,*}"
else
  GPU_ID="0"
fi
if [ -z "${GPU_ID}" ]; then
  echo "ERROR: CUDA_VISIBLE_DEVICES is explicitly empty; refusing GPU launch (R2-11)" >&2
  exit 1
fi

# Mandatory <5s CPU pre-audit gate (G1..G6 + G3 dual-SHA256SUMS + MANDATORY signed G4 VERDICT: PASS) BEFORE GPU allocation!
if [ -z "${PASS_REPORT}" ] || [ ! -f "${PASS_REPORT}" ]; then
  echo "ERROR: STAGE3_PASS_REPORT must point to a signed blinded PASS report before GPU launch (mandatory G4)" >&2
  exit 1
fi
if [ "$(basename "${PASS_REPORT}")" = "SHA256SUMS" ]; then
  echo "ERROR: Refusing SHA256SUMS manifest as signed PASS report (P0.3 G4)" >&2
  exit 1
fi
GATE_ARGS=(--sums "$SCRIPT_DIR/SHA256SUMS" --prereg "$SCRIPT_DIR/FC_NET_V3_2_PREREG.md" --pass-report "${PASS_REPORT}" --require-g4 --max-seconds 5.0)
OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 CUDA_VISIBLE_DEVICES="" "$PY" -I -B "$SCRIPT_DIR/pre_audit_cpu_gate.py" "${GATE_ARGS[@]}"

# Verify output path writability BEFORE acquiring GPU (supports $1 or STAGE3_OUT_DIR for RO snapshots)!
OUT_DIR="$(dirname "${OUT_JSON}")"
if ! mkdir -p "${OUT_DIR}" 2>/dev/null; then
  echo "ERROR: Cannot create output directory: ${OUT_DIR} (pass writable \$1 or set STAGE3_OUT_DIR)" >&2
  exit 1
fi
PROBE_FILE="${OUT_JSON}.sh_write_probe.$$"
if ! : > "${PROBE_FILE}" 2>/dev/null; then
  echo "ERROR: Output path not writable: ${OUT_JSON} (pass writable \$1 or set STAGE3_OUT_DIR)" >&2
  exit 1
fi
rm -f "${PROBE_FILE}"

RUN_ID="stage3-v32-$(date -u +%Y%m%dT%H%M%SZ)-$$-${RANDOM}"
if [[ -e "$OUT_JSON" || -L "$OUT_JSON" ]]; then
  echo "Refusing to overwrite prior evidence: $OUT_JSON" >&2
  exit 1
fi
RUN_RC=0

post_exit_vram_guard() {
  local trap_rc=$?
  local eff_rc="${RUN_RC}"
  if [ "${eff_rc}" -eq 0 ] && [ "${trap_rc}" -ne 0 ]; then
    eff_rc="${trap_rc}"
  fi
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

  if [ ! -f "${OUT_JSON}" ]; then
    echo "ERROR: Expected results JSON missing after run: ${OUT_JSON} (fail-closed R2-11)" >&2
    exit 1
  fi
  local fin_rc=0
  timeout -k 5 30 env CUDA_VISIBLE_DEVICES="" "$PY" -I -B "$SCRIPT_DIR/train_and_falsify_stage3_v3_2.py" \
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
  if [ "${fin_rc}" -eq 0 ]; then
    CUDA_VISIBLE_DEVICES="" "$PY" -I -B "$SCRIPT_DIR/kg_validator_v3_2.py" "${OUT_JSON}" || exit 1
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
  -- "$PY" -I -B "$SCRIPT_DIR/train_and_falsify_stage3_v3_2.py" \
     --run-gpu \
     --run-id "${RUN_ID}" \
     --arms "llama,qwen4_mini,fc_v3_nope_warm,fc_static_deep_v3_2" \
     --seeds "${EXPECTED_SEEDS}" \
     --batch-size 16 \
     --seq-len 256 \
     --same-data-examples 2048 \
     --eq-work-llama-examples 6176 \
     --slot-seconds 140 \
     --hd-backend triton \
     --sparse-backend triton \
     --decode-attn-backend triton \
     --use-wd-csd \
     --out-json "$OUT_JSON" || RUN_RC=$?
