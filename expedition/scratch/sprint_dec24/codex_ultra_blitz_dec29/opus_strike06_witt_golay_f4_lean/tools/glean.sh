#!/usr/bin/env bash
# Run a command under the K-06 host guard (lean pool, >=10 GiB, 900 s), retrying while RAM is short.
# usage: tools/glean.sh '<bash command>'
GUARD="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
for i in $(seq 1 240); do
  out=$(python3 -I -B "$GUARD" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 --wait-seconds 900 -- bash -lc "$1" 2>&1); rc=$?
  if echo "$out" | grep -q "INSUFFICIENT_CPU_RAM\|BACKPRESSURE\|POOL_BUSY\|COMPETING_LEAN_PROCESS\|LOCK"; then sleep 15; continue; fi
  printf '%s\n' "$out"; exit $rc
done
echo "GLEAN: gave up waiting for resources"; exit 99
