#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 CUDA_VISIBLE_DEVICES=""
cd "$(dirname "$0")/../deliverable"
while IFS= read -r -d '' md; do
    report=$(python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$md" --dupes --strict)
    echo "$report"
    grep -q '0 failure(s), 0 warning(s)' <<< "$report"
    if grep -niE 'local[0-9]|lpi-|sop-|sprint[_-]|aletheia|track s|exp-q|audit-|cs-|/home/|/users/|—|---|&mdash;|textemdash|astra|blitz|meridian|orda|aska|expedition|openai|codex|nvidia|apple|cuda|metal|mlx|swift|rtx|h200|m1[ _]|clang|nvcc|g\+\+|torch|lean|lake|python|bash|sha256sum|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay' "$md"; then
        exit 1
    fi
done < <(find . -iname '*.md' -type f -print0 | sort -z)
