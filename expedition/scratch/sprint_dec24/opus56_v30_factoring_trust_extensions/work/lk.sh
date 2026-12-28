#!/bin/bash
# retry a Lean command until the shared pool slot is free
for i in $(seq 1 100); do
  out=$(python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 6 --wait-seconds 60 -- "$@" 2>&1); rc=$?
  if echo "$out" | grep -qE "POOL_FULL|HEAVY_LEAN_CONFLICT|COMPETING_LEAN_PROCESS"; then sleep 10; continue; fi
  echo "$out"; exit $rc
done; echo SLOT_TIMEOUT; exit 99
