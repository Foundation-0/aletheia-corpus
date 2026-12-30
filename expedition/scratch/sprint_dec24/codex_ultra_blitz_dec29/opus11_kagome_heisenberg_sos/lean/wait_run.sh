#!/bin/bash
# wait (at most 25 min) for 12 GiB available, then run under the shared lock
for i in $(seq 1 300); do a=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo); if [ "$a" -ge 12 ]; then flock -w 600 "$HOME/.cache/aletheia-pools/lean.lock" "$(dirname "$0")/run.sh" > "$(dirname "$0")/../lean_receipt.tmp" 2>&1; r=$?; [ $r -eq 3 ] || { mv "$(dirname "$0")/../lean_receipt.tmp" "$(dirname "$0")/../lean_receipt.txt"; exit $r; }; fi; sleep 5; done
