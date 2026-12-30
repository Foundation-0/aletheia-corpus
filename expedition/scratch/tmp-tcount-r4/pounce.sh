#!/usr/bin/env bash
# Probe /tmp quota headroom; when >=64KB is available, copy staged files into the worktree.
set -u
ST=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tmp-tcount-r4/stage/study
WT=/tmp/math0-tcount-records/studies/clifford-t-original-width
LOG=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tmp-tcount-r4/pounce.log

probe() {
  local sz=$1
  dd if=/dev/zero of=/tmp/.qprobe bs=$sz count=1 2>/dev/null && { rm -f /tmp/.qprobe; return 0; }
  rm -f /tmp/.qprobe 2>/dev/null; return 1
}

for i in $(seq 1 240); do
  if probe 65536; then
    echo "$(date +%H:%M:%S) headroom OK, pouncing" | tee -a "$LOG"
    ok=1
    for f in README.md REPORT.md SHA256SUMS receipts/isolated.txt receipts/optimized.txt; do
      if cp "$ST/$f" "$WT/$f" 2>>"$LOG"; then
        echo "$(date +%H:%M:%S) copied $f" | tee -a "$LOG"
      else
        echo "$(date +%H:%M:%S) FAILED $f" | tee -a "$LOG"; ok=0; break
      fi
    done
    if [ "$ok" = 1 ]; then
      if diff -r "$ST" "$WT" >/dev/null 2>&1; then
        echo "$(date +%H:%M:%S) POUNCE COMPLETE: worktree matches staging" | tee -a "$LOG"
        exit 0
      else
        echo "$(date +%H:%M:%S) diff mismatch after copy" | tee -a "$LOG"
        diff -rq "$ST" "$WT" 2>&1 | tee -a "$LOG"
        exit 1
      fi
    fi
  fi
  sleep 5
done
echo "$(date +%H:%M:%S) no headroom after 20 minutes" | tee -a "$LOG"
exit 2
