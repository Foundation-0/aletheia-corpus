#!/usr/bin/env bash
set -euo pipefail
mkdir -p runs
for seed in 101 102; do 
 (
 for s in 445 445z; do
  prefix=runs/r2_${s}_${seed}
  ./walk "$seed" 450000000 0 23 191 1 3000000 "$prefix" 40 < "$s.in" > "$prefix.log"
  ./lift "$prefix"_*.in > "$prefix.lifts"
 done
 ) &
done
wait
cat runs/r2*.log
