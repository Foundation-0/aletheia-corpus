#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
for f in deliverable/*.md ASTRA_LOCAL22_RECEIPT.md; do
  if test -f "$f"; then
    python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$f" --dupes --strict
    if grep -nP '\x{2014}|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay' "$f"; then exit 1; fi
  fi
done
