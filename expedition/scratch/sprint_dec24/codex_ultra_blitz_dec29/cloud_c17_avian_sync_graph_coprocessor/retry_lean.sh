#!/bin/bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c17_avian_sync_graph_coprocessor
for i in $(seq 1 40); do
  python3 [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --wait-seconds 120 --timeout-seconds 900 -- bash -lc 'cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c17_avian_sync_graph_coprocessor/lean_verify && lake build && lake env leanchecker --fresh C17' > lean_guard_run.log 2>&1
  RC=$?
  echo "attempt $i RC=$RC $(date -u +%H:%M:%S)" >> retry_lean_status.log
  if [ $RC -eq 0 ]; then echo "SUCCESS" >> retry_lean_status.log; exit 0; fi
  sleep 45
done
echo "GAVE_UP" >> retry_lean_status.log
exit 1
