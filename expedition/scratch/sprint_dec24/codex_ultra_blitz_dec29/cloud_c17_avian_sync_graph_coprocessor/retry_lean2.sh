#!/bin/bash
WS=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c17_avian_sync_graph_coprocessor
STAGED=[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0-c17/studies/avian-formation-turns-graph-coprocessor
GUARD=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
cd "$WS"
for i in $(seq 1 60); do
  python3 "$GUARD" --exec --pool lean --min-mem-gib 10 --wait-seconds 120 --timeout-seconds 900 -- bash -lc "
    set -e
    cd '$WS/lean_verify'
    lake build
    lake env leanchecker --fresh C17
    echo LOCAL_C17_OK
    cd '$STAGED'
    lake build
    lake env leanchecker --fresh AvianFormationTurns
    echo STAGED_OK
  " > "$WS/lean_guard_run.log" 2>&1
  RC=$?
  echo "attempt $i RC=$RC $(date -u +%H:%M:%S)" >> "$WS/retry_lean_status.log"
  if [ $RC -eq 0 ]; then echo "SUCCESS" >> "$WS/retry_lean_status.log"; exit 0; fi
  sleep 40
done
echo "GAVE_UP" >> "$WS/retry_lean_status.log"
exit 1
