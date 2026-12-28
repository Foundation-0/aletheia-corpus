#!/bin/bash
set -eu
for stage in "$@"; do
  for attempt in {1..100}; do
    if bash guard.sh "$stage" > "logs/$stage" 2>&1; then
        tail -3 "logs/$stage"
        break
    fi
    if ! grep -Eq '^ERROR\[(HEAVY_LEAN_CONFLICT|POOL_FULL|LOW_MEM|MEM_AVAILABLE|GPU_BUSY)' "logs/$stage"; then
        tail -30 "logs/$stage"
        exit 1
    fi
    cat "logs/$stage" >> logs/admissions
    sleep 6
  done
  grep -q 'nvidia-smi exit MiB' "logs/$stage" || exit 1
done
