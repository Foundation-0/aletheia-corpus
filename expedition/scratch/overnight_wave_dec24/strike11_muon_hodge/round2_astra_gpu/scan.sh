set -euo pipefail
if grep -rniE '—|–|&mdash|textemdash|lpi-|sop-|kg-|strike|round|neon|astra|opus|/home/|sk-[A-Za-z0-9]{16}|gh[pousr]_|github_pat_|hf_[a-zA-Z0-9]{20}|BEGIN .*PRIVATE KEY|AKIA[A-Z0-9]{16}|(token|secret|api_key|password)\s*=\s*["\x27]' "$@"; then exit 1; fi
if grep -rniE 'notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|once this ships|when this merges|if this one lands|should be closed' "$@"; then exit 1; fi
