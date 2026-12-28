set -e
for file in deliverable/*.md; do
  if grep -niE '—|&mdash;|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|/home/|local28|local22|ASTRA' "$file"; then exit 1; fi
  python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$file" --dupes --strict
done
