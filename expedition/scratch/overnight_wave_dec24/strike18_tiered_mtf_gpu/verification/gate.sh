#!/usr/bin/env bash
set -eu
for file in "$@"; do
    if grep -Ein '—|&mdash;|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|once this ships|when this merges|if this one lands|should be closed|/home/|Strike [0-9]|LPI-|SOP-|Wave [0-9]|\bK[1-5]\b' "$file"; then exit 1; fi
    python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes "$file"
done
