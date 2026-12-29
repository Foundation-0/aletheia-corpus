#!/usr/bin/env bash
# usage: pool.sh 'command run inside deliverable/'
d="$(cd "$(dirname "$0")/../deliverable" && pwd)"
for i in $(seq 1 4000); do
  out=$(python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 600 --min-mem-gib 4 --timeout-seconds 600 -- bash -lc "cd $d && $1" 2>&1); rc=$?
  if echo "$out" | grep -qE 'COMPETING_LEAN_PROCESS|INSUFFICIENT_CPU_RAM|POOL_FULL|HEAVY_LEAN_CONFLICT'; then sleep 0.4; continue; fi
  echo "$out"; exit $rc
done
echo "$out"; exit 99
