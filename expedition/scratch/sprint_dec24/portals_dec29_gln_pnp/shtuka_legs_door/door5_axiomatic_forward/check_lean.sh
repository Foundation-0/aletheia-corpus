#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
file=AxiomaticShtukaCore.lean
bin="${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}"
if grep -nE '\b(sorry|admit|axiom|unsafe|opaque|extern|native_decide|implemented_by)\b' "$file"; then exit 1; fi
gpu=$(nvidia-smi --query-gpu=utilization.gpu --format=csv,noheader,nounits || echo unknown)
pids=$(nvidia-smi --query-compute-apps=pid --format=csv,noheader || echo unknown)
echo "GPU $gpu%, compute PID [$pids]"
if [[ "$gpu" != 0 || -n "$pids" || ! -x "$bin" ]]; then
  echo uncompiled_source
  exit 3
fi
sha256sum "$file"
timeout 3s "$bin" --version
timeout 8s "$bin" -j1 -DwarningAsError=true "$file"
{
  cat "$file"
  for t in transport automorphism selfDual tensorCompatibility tensorCriterion noUnconditionalTensor; do
    echo "#print axioms Door5.AxiomaticExtremalLattice.$t"
  done
  for t in piecewise pathEdge tails prefixDegree conservation; do
    echo "#print axioms Door5.AxiomaticShtukaCondition.$t"
  done
} | timeout 8s "$bin" -j1 -DwarningAsError=true --stdin
echo "Lean check PASS"
