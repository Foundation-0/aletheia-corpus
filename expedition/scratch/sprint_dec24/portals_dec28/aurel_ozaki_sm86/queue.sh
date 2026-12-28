#!/bin/bash
set -eu
log=$1
shift
for i in {1..120}; do
 if bash guard.sh "$@" > "$log" 2>&1; then tail -4 "$log"; exit 0; fi
 if ! grep -qE 'ERROR\[(HEAVY_LEAN_CONFLICT|POOL_BUSY|GPU_BUSY|MEM)' "$log"; then tail -15 "$log"; exit 1; fi
 sleep 10
done
exit 2
