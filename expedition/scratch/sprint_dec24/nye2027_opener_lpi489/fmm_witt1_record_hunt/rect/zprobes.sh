#!/usr/bin/env bash
set -euo pipefail
g++ -O3 -march=native -Wall -Wextra zwalk.cpp -o zwalk
for extra in 0 1; do 
 (
 for bias in 100 75 20; do
  for s in 445z 455; do
   prefix=runs/z_${s}_${extra}_${bias}
   ./zwalk "$((4890+extra+bias))" 65000000 "$extra" 31 139 "$bias" 2 "$prefix.z" < "$s.z" > "$prefix.log"
  done
 done
 ) &
done
wait
