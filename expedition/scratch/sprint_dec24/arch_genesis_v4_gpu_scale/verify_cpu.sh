#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 TRITON_DEFAULT_FP_FUSION=1 FLA_TILELANG=0
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
unset PYTHONPATH TRITON_INTERPRET
cd "$(dirname "${BASH_SOURCE[0]}")"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
bash -n run_cdqi_1m_gpu.sh
sha256sum -c SHA256SUMS
if ./run_cdqi_1m_gpu.sh "$work/forbidden" 2>"$work/refusal"; then exit 1; fi
grep -q 'explicit exclusive device' "$work/refusal"
modes=(base optimized strict)
pids=()
for mode in "${modes[@]}"; do
  case "$mode" in
    base) flags=(-I -B) ;;
    optimized) flags=(-I -O -B) ;;
    strict) flags=(-I -B -W error) ;;
  esac
  echo "R4 ${flags[*]}"
  "$py" "${flags[@]}" test_cdqi_1m_cpu.py >"$work/$mode" &
  pids+=("$!")
done
rc=0
for pid in "${pids[@]}"; do wait "$pid" || rc=$?; done
[[ $rc == 0 ]] || exit "$rc"
for mode in "${modes[@]}"; do
  cmp "$work/base" "$work/$mode"
  (cd "$work" && sha256sum "$mode")
done
cat "$work/base"
sha256sum -c --quiet SHA256SUMS
echo "R4 CPU PASS. G4 is pending independent review."
