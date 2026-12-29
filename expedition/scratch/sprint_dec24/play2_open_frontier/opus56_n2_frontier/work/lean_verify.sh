#!/bin/bash
# usage: lean_verify.sh DIR LOG ; runs build, axiom audit, leanchecker --fresh as separate guarded commands
DIR=$1; LOG=$2; G="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
cd "$DIR" || exit 9
: > "$LOG"
guarded() {  # retry while the pool is busy
  for attempt in $(seq 1 40); do
    out=$(python3 -I -B "$G" --exec --pool lean --wait-seconds 600 -- "$@" 2>&1); rc=$?
    if echo "$out" | grep -q "POOL_FULL\|HEAVY_LEAN_CONFLICT"; then echo "[busy attempt $attempt]" >> "$LOG"; sleep 30; continue; fi
    echo "$out" | tail -15 >> "$LOG"; return $rc
  done; return 99
}
S=$SECONDS; guarded lake build --wfail; echo "BUILD_RC=$? t=$((SECONDS-S))s" >> "$LOG"
S=$SECONDS; guarded lake env lean AxiomAudit.lean; echo "AUDIT_RC=$? t=$((SECONDS-S))s" >> "$LOG"
S=$SECONDS; guarded lake env "$HOME/.local/bin/leanchecker" --fresh OreStrong < /dev/null; echo "LEANCHECKER_FRESH_RC=$? t=$((SECONDS-S))s" >> "$LOG"
echo DONE >> "$LOG"
