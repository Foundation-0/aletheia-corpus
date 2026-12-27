#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for m in base opt warn; do
    bash gpu.sh diagnostic "$m" > "diagnostic-$m.log" 2>&1
    cmp diagnostic-base.json "diagnostic-$m.json"
done
