#!/bin/bash
# Run a command under the host Lean pool guard; retry while the slot is busy or a competing
# Lean process is active. Output of the final attempt goes to stdout/stderr.
for attempt in $(seq 1 240); do
  out=$(mktemp)
  python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec --wait-seconds 600 --timeout-seconds 900 -- "$@" >"$out" 2>&1
  rc=$?
  if grep -q "COMPETING_LEAN_PROCESS\|POOL_FULL\|HEAVY_LEAN_CONFLICT" "$out" && [ $(wc -l <"$out") -le 3 ]; then
    rm -f "$out"; sleep 15; continue
  fi
  cat "$out"; rm -f "$out"; exit $rc
done
echo "guard: gave up"; exit 99
