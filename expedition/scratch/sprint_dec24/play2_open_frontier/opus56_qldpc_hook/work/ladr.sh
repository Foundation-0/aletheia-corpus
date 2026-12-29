#!/bin/bash
# wait (cheaply) for memory, then run the guarded compile; retry if the guard still refuses
d="$(dirname "$0")"
for i in $(seq 1 600); do
  a=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)
  if [ $a -ge 13 ]; then "$d/lad.sh" "$@"; grep -q "INSUFFICIENT\|POOL_FULL\|CONFLICT\|ERROR\[" "$d/chk.out" || break; fi
  sleep 10
done; head -c 9000 "$d/chk.out"
