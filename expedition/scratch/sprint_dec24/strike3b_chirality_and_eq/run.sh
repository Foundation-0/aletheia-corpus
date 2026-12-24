#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export WEIGHTS=0
case "$1" in scan|hard) script=$1 ;; depth|chart|full) script=scan ;; precision) script=hard ;; *) exit 2;; esac
start=$(date +%s%N)
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$PWD/$script.py" "$1" > "$1.log" 2>&1
for i in {1..30}; do
  used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits -i 0)
  if ((used<50)); then break; fi
  sleep 0.2
done
printf '{"start_ns":%s,"guard_to_release_ns":%s,"released_MiB":%s}\n' "$start" "$(($(date +%s%N)-start))" "$used" | tee "$1.release.json"
((used<50))
