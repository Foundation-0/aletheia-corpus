#!/bin/bash
# Dev helper: compile one Lean file through the shared resource guard (retrying while the
# shared Lean slot is busy), then report exit code, wall time and peak child RSS.
f="$(readlink -f "$1")"; here="$(dirname "$(readlink -f "$0")")"
for i in $(seq 1 400); do
  out=$(python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --wait-seconds 3600 --timeout-seconds 900 -- bash -c "cd '$(dirname "$f")' && python3 -I -B '$here/rss.py' lean -j1 -M 1500 -DwarningAsError=true -DautoImplicit=false '$(basename "$f")' 2>&1" 2>&1)
  if echo "$out" | head -1 | grep -qE '^ERROR\[(POOL_FULL|INSUFFICIENT_CPU_RAM|HIGH_MEMORY_PRESSURE|COMPETING_LEAN_PROCESS|HEAVY_LEAN_CONFLICT|COMPETING_HEAVY_LOADER)\]'; then sleep 15; continue; fi
  echo "$out"; exit 0
done
echo "guard never admitted"; exit 1
