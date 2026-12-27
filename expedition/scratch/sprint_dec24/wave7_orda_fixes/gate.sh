set -euo pipefail
for f in "$@"; do
 if grep -niE '—| – | -- |notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|once this ships|when this merges|if this one lands|should be closed|@[a-zA-Z0-9_]' "$f"; then exit 1; fi
 python3 -I -B "$GATE" --dupes --strict "$f" |tee "$f.gate"
 grep -Fqx 'summary: 0 failure(s), 0 warning(s)' "$f.gate"
done
