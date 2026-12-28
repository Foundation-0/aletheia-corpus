#!/bin/bash
cd "$(dirname "$0")/deliverable"
for stage in "$@"; do
  for attempt in {1..80}; do
    if ./stage.sh "$stage" > "../$stage.out" 2>&1; then break; fi
    tail -20 "../$stage.out"
    grep -qE 'HEAVY_LEAN_CONFLICT|MEMORY|POOL_BUSY' "../$stage.out" || exit 1
    sleep 12
  done
  tail -12 "../$stage.out"
  test -s "results/$stage.idle" || exit 1
done
