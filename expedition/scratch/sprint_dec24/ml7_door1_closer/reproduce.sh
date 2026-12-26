#!/usr/bin/env bash
# Run from a copy of the artifact directory to preserve the original receipts.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TOKENIZERS_PARALLELISM=false
export TRITON_DEFAULT_FP_FUSION=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guarded_run() {
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 720 -- "$py" -I -B "$@"
}
run_arm_set() {
  local receipt="$1"
  shift
  guarded_run door1_ml7_closer.py --out "$receipt.json" "$@" 2>&1 | sed -u "s|$HOME|~|g" | tee "$receipt.log"
}
run_arm_set cycle1
run_arm_set cycle2 --cycle2 --only RESTORE_GDP_gate RESTORE_O RESTORE_QKV RESTORE_W_down RESTORE_W_in C2_DIAG C2_PULLBACK
run_arm_set gemma --gemma
run_arm_set output --cycle2 --only C2_O C2_DIAG_O
run_arm_set worked --worked
guarded_run verify.py --post > idle.json
"$py" -I -B verify.py
"$py" -I -B collect.py
"$py" -I -B report.py
sha256sum --check SHA256SUMS
