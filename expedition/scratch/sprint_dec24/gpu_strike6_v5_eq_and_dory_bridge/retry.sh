#!/bin/bash
set -eu
for i in {1..120}; do
  rc=0
  bash local.sh "$@" > "$1-$2.log" 2>&1 || rc=$?
  if grep -qE '^ERROR\[(HEAVY_LEAN_CONFLICT|POOL_FULL|HIGH_MEMORY_PRESSURE|COMPETING_HEAVY_LOADER|GPU_COMPUTE_BUSY|GPU_MEMORY_BUSY|INSUFFICIENT_CPU_RAM)' "$1-$2.log"; then sleep 4; continue; fi
  tail -20 "$1-$2.log"
  exit "$rc"
done
exit 1
