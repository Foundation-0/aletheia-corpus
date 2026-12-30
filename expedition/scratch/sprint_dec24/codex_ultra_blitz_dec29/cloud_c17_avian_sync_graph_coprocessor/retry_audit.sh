#!/bin/bash
WS=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c17_avian_sync_graph_coprocessor
GUARD=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
cd "$WS"
for i in $(seq 1 900); do
  python3 "$GUARD" --exec --pool lean --min-mem-gib 10 --wait-seconds 30 --timeout-seconds 900 -- bash -lc "
    set -e
    cd '$WS/lean_verify'
    lake env lean Audit.lean
  " > "$WS/audit_run.log" 2>&1
  RC=$?
  echo "audit attempt $i RC=$RC $(date -u +%H:%M:%S)" >> "$WS/retry_lean_status.log"
  if [ $RC -eq 0 ]; then echo "AUDIT_SUCCESS" >> "$WS/retry_lean_status.log"; exit 0; fi
  sleep 6
done
echo "AUDIT_GAVE_UP" >> "$WS/retry_lean_status.log"
exit 1
