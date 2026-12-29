#!/bin/bash
# guarded run; retries only while admission is refused (at most ~25 min)
for i in $(seq 150); do
  out=$(python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 60 --min-mem-gib 4 --timeout-seconds 600 -- bash -c "$1" 2>&1); rc=$?
  if grep -qE '^ERROR\[(POOL_FULL|HEAVY_LEAN_CONFLICT|COMPETING_LEAN_PROCESS|LOW_|INSUFFICIENT)' <<<"$out"; then sleep 5; continue; fi
  echo "$out"; exit $rc
done
echo "ADMISSION TIMEOUT: $out"; exit 75
