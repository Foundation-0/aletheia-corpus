#!/bin/bash
# Serialized Lean runner: holds $HOME/.cache/aletheia-pools/lean.lock (flock) for the whole
# run, and inside it admits through the shared host resource guard (lean pool), retrying while
# another agent's Lean job holds the slot. Usage: lk.sh <workdir> <command...>
dir="$1"; shift
lock="$HOME/.cache/aletheia-pools/lean.lock"
here="$(dirname "$(readlink -f "$0")")"
exec 9>>"$lock"
flock 9
for i in $(seq 1 600); do
  out=$(python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --wait-seconds 3600 --timeout-seconds 1800 -- bash -c "cd '$dir' && python3 -I -B '$here/rss.py' $*" 2>&1)
  if echo "$out" | head -1 | grep -qE '^ERROR\[(POOL_FULL|INSUFFICIENT_CPU_RAM|HIGH_MEMORY_PRESSURE|COMPETING_LEAN_PROCESS|HEAVY_LEAN_CONFLICT|COMPETING_HEAVY_LOADER)\]'; then sleep 10; continue; fi
  echo "$out"; exit 0
done
echo "guard never admitted"; exit 1
