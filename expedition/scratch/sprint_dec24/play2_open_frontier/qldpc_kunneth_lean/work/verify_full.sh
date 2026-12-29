#!/usr/bin/env bash
# verify_full.sh DIR OUT : clean build, axiom audit, fresh replay. Stops at the first failure.
cd "$1" || exit 1; o="$2"; mkdir -p "$o"
step() { local n=$1; shift; SECONDS=0; "$@" < /dev/null > "$o/$n.txt" 2>&1; local rc=$?; echo "$n RC=$rc t=${SECONDS}s"; [ $rc = 0 ] || { grep -v '^trace' "$o/$n.txt" | cut -c1-500 | tail -40; exit $rc; }; }
rm -rf .lake
step build lake build --wfail
step audit lake env lean AxiomAudit.lean
step check_lib lake env "$HOME/.local/bin/leanchecker" --fresh QldpcKunneth
