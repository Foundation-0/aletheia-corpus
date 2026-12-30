#!/usr/bin/env bash
# Apply the matched audit even to same-weight peers in broader locality classes.
set -eu
source env.sh
mkdir -p results/peers
for slug in ${*:-120-2-13 140-20-9 144-18-10 150-30-11-b 160-32-10-c 128-32-8}; do
    path=candidates/$slug/codes/$slug.json
    if [ ! -f "$path" ]; then continue; fi
    out=results/peers/$slug
    tests=100000
    case "$slug" in 120-2-13|140-20-9) tests=2000000 ;; esac
    rc=0
    "$PYOFF" "$UPSTREAM"/research/audits/leader_audit.py pair "$path" --threads 1 --pair-depth 10 --trials "$tests" --seeds 51 52 --json-out "$out.json" >"$out.log" 2>&1 || rc=$?
    echo "$rc" >"$out.rc"
    tail -4 "$out.log"
    if [ "$rc" -ne 0 ];then exit "$rc";fi
done
