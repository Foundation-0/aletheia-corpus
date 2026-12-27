#!/usr/bin/env bash
set -euo pipefail

# Guarded GPU Builder for Dory 2.0 4B Unified Cross-Silicon Release (Tier 1 ANE+sm_86 & Tier 2 TFP6 IH-4)
# DO NOT RUN until GPU slot is idle and CPU preflight passes!
# Stages ALL weights/artifacts strictly under $HOME/hf-releases/dory-2.0-4b-spheremap-v2/ (WEIGHTS=0 in expedition/).

export HF_HUB_OFFLINE=1
export TRANSFORMERS_OFFLINE=1
export PYTHONNOUSERSITE=1
export PYTHONDONTWRITEBYTECODE=1
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export TRITON_DEFAULT_FP_FUSION=1
export FLA_TILELANG=0

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
GUARD="$HOME/Projects/expedition/scripts/host_resource_guard.py"
STAGE_DIR="${DORY_V2_STAGE_DIR:-$HOME/hf-releases/dory-2.0-4b-spheremap-v2}"
TIER="${1:-both}"
BEAM_W="${DORY_V2_BEAM_W:-8}"
TRITON_BEAM_FLAG="${DORY_V2_TRITON_BEAM_FLAG:---triton-beam}"

# Enforce WEIGHTS=0 inside expedition/ before acquiring GPU
case "$(readlink -m "$STAGE_DIR")" in
  "$HOME/Projects/expedition"*)
    echo "ERROR: Refusing staging directory inside expedition/: $STAGE_DIR" >&2
    exit 1
    ;;
esac

# Mandatory CPU-only verification preflight BEFORE GPU allocation
CUDA_VISIBLE_DEVICES="" "$PY" -I -B "$SCRIPT_DIR/test_dory_v2_release_cpu.py"

post_exit_vram_guard() {
  local rc=$?
  local exit_vram=""
  if command -v nvidia-smi >/dev/null 2>&1; then
    exit_vram="$(timeout -k 5 15 nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits 2>/dev/null | head -n 1 | tr -d '[:space:]')"
    echo "POST_EXIT_VRAM_MIB=${exit_vram}"
    if [[ "${exit_vram}" =~ ^[0-9]+$ ]] && [ "${exit_vram}" -ge 50 ]; then
      echo "ERROR: Post-exit VRAM leak (${exit_vram} MiB >= 50 MiB)" >&2
      exit 1
    fi
  fi
  exit "$rc"
}
trap post_exit_vram_guard EXIT

"$PY" -I -B "$GUARD" \
  --exec \
  --pool heavy \
  --require-gpu-idle \
  --min-mem-gib 14 \
  --timeout-seconds 3600 \
  -- "$PY" -I -B "$SCRIPT_DIR/quantize_dory_v2_release.py" \
     --mode build-gpu \
     --tier "${TIER}" \
     --beam-width "${BEAM_W}" \
     "${TRITON_BEAM_FLAG}" \
     --stage-dir "${STAGE_DIR}"
