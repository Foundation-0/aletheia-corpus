#!/bin/bash
# guarded wrapper that retries while the lean pool is busy
G="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
for i in $(seq 1 60); do
  out=$(python3 -I -B "$G" --exec --pool lean --wait-seconds 600 -- "$@" 2>&1 </dev/null); rc=$?
  if echo "$out" | grep -q "POOL_FULL\|HEAVY_LEAN_CONFLICT"; then sleep 15; continue; fi
  echo "$out"; echo "RC=$rc"; exit $rc
done
echo POOL_NEVER_FREE; exit 99
