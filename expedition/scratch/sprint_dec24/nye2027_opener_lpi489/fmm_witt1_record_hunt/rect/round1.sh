#!/usr/bin/env bash
set -euo pipefail
g++ -O3 -std=c++17 -march=native -Wall -Wextra walk.cpp -o walk
mkdir -p runs
for extra in 0 1 2; do 
 (
 for s in 445 455 345 355 445z; do
  prefix=runs/r1_${s}_${extra}
  seed=$((20270000+${s%z}*10+extra))
  ./walk "$seed" 100000000 "$extra" 23 191 96 5000000 "$prefix" 5 < "$s.in" > "$prefix.log"
 done
 ) &
done
wait
cat runs/r1*.log
