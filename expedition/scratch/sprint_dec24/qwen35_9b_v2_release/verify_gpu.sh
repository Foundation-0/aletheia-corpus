#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for mode in base opt warn; do
  bash gpu.sh parity "$mode" > "parity-$mode.log" 2>&1
  cmp parity-base.json "parity-$mode.json"
done
bash gpu.sh roundtrip base > roundtrip-base.log 2>&1
for mode in base opt warn; do
  bash gpu.sh evaluate "$mode" > "evaluate-$mode.log" 2>&1
done
