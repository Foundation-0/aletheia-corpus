#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for mode in "$@"; do
  nvidia-smi --query-gpu=timestamp,uuid,clocks.sm,clocks.mem,pcie.link.gen.current,pcie.link.width.current,temperature.gpu,memory.used --format=csv,nounits -lms 100 > "clocks_$mode.csv" &
  monitor=$!
  trap 'kill "$monitor" 2>/dev/null || true' EXIT
  ./run_guarded.sh "$mode" 2>&1 | tee "run_$mode.log"
  kill "$monitor" || true
  wait "$monitor" || true
  trap - EXIT
done
