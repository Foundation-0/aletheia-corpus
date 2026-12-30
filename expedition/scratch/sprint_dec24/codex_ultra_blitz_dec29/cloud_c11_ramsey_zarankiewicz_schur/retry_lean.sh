#!/bin/bash
# Wait for a clear window (no lake/leanchecker processes, MemAvailable >= 10.5 GiB,
# lean pool slot not held), then run the guarded C11 Lean build immediately.
WS="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c11_ramsey_zarankiewicz_schur"
GUARD="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py"
LOCK="$HOME/.cache/aletheia-locks/pool_lean_slot_0_of_2.lock"

clear_window() {
  # any lake/leanchecker process running?
  if ps -eo comm= | grep -qxE 'lake|leanchecker'; then return 1; fi
  # memory headroom
  local avail_kib=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
  if [ "$avail_kib" -lt 11000000 ]; then return 1; fi
  # pool slot held? (flock test via python)
  python3 - "$LOCK" <<'EOF'
import fcntl, sys
try:
    fd = open(sys.argv[1], 'r')
    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    fcntl.flock(fd, fcntl.LOCK_UN)
    fd.close()
    sys.exit(0)
except BlockingIOError:
    sys.exit(1)
except FileNotFoundError:
    sys.exit(0)
EOF
}

for i in $(seq 1 200); do
  if clear_window; then
    echo "window open at $(date +%H:%M:%S), launching guard (attempt $i)" >> "$WS/lean_retry.log"
    cd "$WS/lean_verify" || exit 1
    python3 -I -B "$GUARD" --exec --pool lean --min-mem-gib 10 --wait-seconds 60 --timeout-seconds 900 -- \
      bash -lc 'lake build && lake env leanchecker --fresh CLOUD_C11 && lake env lean Audit.lean' \
      > "$WS/lean_build.log" 2>&1
    rc=$?
    echo "guard rc=$rc $(date +%H:%M:%S)" >> "$WS/lean_retry.log"
    if [ $rc -eq 0 ]; then
      echo "GUARD_RC=0" >> "$WS/lean_build.log"
      exit 0
    fi
  fi
  sleep 15
done
echo "GUARD_RC=exhausted" >> "$WS/lean_build.log"
exit 1
