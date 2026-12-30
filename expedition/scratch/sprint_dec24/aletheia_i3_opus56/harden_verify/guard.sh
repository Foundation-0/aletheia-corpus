#!/bin/bash
# Runs a command in the Lean pool; waits while the slot is taken.
for i in $(seq 1 60); do
  out=$(PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- "$@" 2>&1); rc=$?
  if grep -qE 'POOL_FULL|HEAVY_LEAN_CONFLICT' <<<"$out"; then sleep 5; else break; fi
done
echo "$out"; exit $rc
