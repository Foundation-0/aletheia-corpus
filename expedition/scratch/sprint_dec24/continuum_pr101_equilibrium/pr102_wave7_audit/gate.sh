#!/usr/bin/env bash
set -euo pipefail
file="$1"
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict "$file"
for pattern in '/home/' 'LPI-' 'SOP-' 'CS-' 'Door ' 'EXP-Q' '—'; do
    if grep -nF -- "$pattern" "$file"; then exit 1; else test "$?" = 1; fi
    printf '%s 0 matches\n' "$pattern"
done
if grep -niE 'notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|once this ships|when this merges|if this one lands|should be closed' "$file"; then exit 1; else test "$?" = 1; fi
sha256sum "$file"
