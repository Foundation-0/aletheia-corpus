#!/bin/bash
set -eu
while [[ $# -gt 0 ]]; do
  until ./retry.sh "$1" "$2" >"$1-$2.log" 2>&1; do
    if test -f "deliverable/results/$1-$2.nvml.json" || ! grep -q 'HEAVY_LEAN_CONFLICT' "$1-$2.log"; then exit 1; fi
    cat "$1-$2.log" >>guard.log
    sleep 10
  done
  shift 2
done
