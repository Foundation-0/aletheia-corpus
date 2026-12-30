#!/bin/bash
# e2e_parallel.sh REPO OUT [python flags]: all I3 tests with real Lean, in three parts of 5 cores each, inside one slot of the Lean pool.
repo=$1; out=$2; shift 2; here=$(dirname "$0"); export ALETHEIA_LEAN_E2E=1 PYTHONDONTWRITEBYTECODE=1; pids=()
for k in 0 1 2; do taskset -c $((k*5))-$((k*5+4)) python3 "$@" "$here/e2e_part.py" "$repo" 3 $k > "$out.$k.log" 2>&1 & pids+=($!); done
rc=0; for p in "${pids[@]}"; do wait $p || rc=1; done; grep -h '^PART' "$out".?.log; exit $rc
