#!/usr/bin/env bash
set -euo pipefail
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1
export TRITON_DEFAULT_FP_FUSION=1 FLA_TILELANG=0 CUBLAS_WORKSPACE_CONFIG=:4096:8
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export PYTORCH_ALLOC_CONF=expandable_segments:True
unset PYTHONPATH TRITON_INTERPRET
root="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guard="$HOME/Projects/expedition/scripts/host_resource_guard.py"
[[ ${CUDA_VISIBLE_DEVICES-} == 0 ]] || { echo 'Need explicit exclusive device 0' >&2; exit 1; }
report="${CDQI_PASS_REPORT:?G4 signed blinded PASS is required}"
[[ $# == 1 ]] || { echo 'Supply one new JSON output path' >&2; exit 1; }
out="$1"
[[ ! -e "$out" && ! -L "$out" ]] || { echo 'Refusing overwrite' >&2; exit 1; }
mkdir -p -- "$(dirname -- "$out")"
work="$(mktemp -d "$(dirname -- "$out")/.cdqi.XXXXXXXX")"
run_id="$(date -u +%Y%m%dT%H%M%SZ)-$$-${RANDOM}"
echo "Pending evidence directory $work"
export CDQI_PREFLIGHT_SHA
CDQI_PREFLIGHT_SHA="$(sha256sum "$root/SHA256SUMS" | cut -d' ' -f1)"
CUDA_VISIBLE_DEVICES="" "$py" -I -B "$root/pre_audit_cdqi_1m.py" --require-g4 --pass-report "$report"
echo "0fc9fe18215819c22d9bdee85d2cb41c8628240a45fdd2be99fc9a7dd712d85e  $guard" | sha256sum -c -
rc=0
"$py" -I -B "$guard" --exec --pool heavy --require-gpu-idle --min-mem-gib 12 --timeout-seconds 14400 -- \
    env -u PYTORCH_CUDA_ALLOC_CONF "$py" -I -B "$root/train_falsify_cdqi_1m.py" \
    --run-id "$run_id" --report "$report" --out "$work/pending.json" || rc=$?
used="$(timeout -k 5 15 nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)"
[[ $used =~ ^[0-9]+$ ]] || { echo 'Invalid post-exit VRAM reading' >&2; exit 1; }
echo "POST_EXIT_RUN_ID=$run_id POST_EXIT_VRAM_MIB=$used GUARD_RC=$rc"
[[ $rc == 0 && -f "$work/pending.json" ]] || exit 1
CUDA_VISIBLE_DEVICES="" "$py" -I -B "$root/validate_cdqi_1m.py" "$work/pending.json" \
    --finalize "$out" --run-id "$run_id" --used "$used" --report "$report"
CUDA_VISIBLE_DEVICES="" "$py" -I -B "$root/validate_cdqi_1m.py" "$out" --report "$report"
