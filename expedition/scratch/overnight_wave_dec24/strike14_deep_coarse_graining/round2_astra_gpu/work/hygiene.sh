set -euo pipefail
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes "$@"
if grep -inE '—|&mdash;|[[:space:]]–[[:space:]]|LPI-|SOP-|KG-|Strike[ -]?[0-9]|Round[ -]?[0-9]|DCG[-0-9]|Neon|Astra|Opus|/home/|gh[pousr]_[a-zA-Z0-9]{20,}|github_pat_|sk-[a-zA-Z0-9]{20,}|BEGIN .*PRIVATE KEY|AKIA[A-Z0-9]{16}|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|once this ships|when this merges|should be closed' "$@"; then exit 1;fi
