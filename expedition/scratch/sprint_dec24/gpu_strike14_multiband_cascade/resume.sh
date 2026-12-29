#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/deliverable"
last=../retry.log
for i in {1..5}; do
  until grep -q 'post-exit' "$last"; do sleep 2; done
  grep -Eq '^ERROR\[(HIGH_MEMORY_PRESSURE|INSUFFICIENT_CPU_RAM|HEAVY_LEAN_CONFLICT)' "$last" || break
  until awk '/MemAvailable:/ {exit ($2<12582912)}' /proc/meminfo; do sleep 1; done
  last=../retry"$i".log
  ./run.sh results resume > "$last" 2>&1 || true
done
tail -20 "$last"
