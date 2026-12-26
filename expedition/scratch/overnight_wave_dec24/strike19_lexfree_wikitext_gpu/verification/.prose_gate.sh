#!/usr/bin/env bash
set -euo pipefail
for file in "$@"; do
    if grep -niP '\x{2014}|/home/|SOP-|LPI-|\bK[1-5]\b|Strike [0-9]|Wave [0-9]|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|once this ships|when this merges|if this one lands|should be closed' "$file"; then exit 1; fi
    python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$file"
    python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes "$file"
done
