#!/bin/bash
set -eu
source env.sh
while true; do
 file=$1-$2.log
 if ./deliverable/stage.sh "$1" "$2" >"$file" 2>&1; then tail -7 "$file"; exit; fi
 if [[ -f deliverable/results/$1-$2.nvml.json ]] || ! grep -qE 'HEAVY_LEAN_CONFLICT|GPU_BUSY|INSUFFICIENT_MEM|POOL_BUSY|GPU_NOT_IDLE' "$file"; then cat "$file"; exit 1; fi
 tail -6 "$file"
 sleep 20
done
