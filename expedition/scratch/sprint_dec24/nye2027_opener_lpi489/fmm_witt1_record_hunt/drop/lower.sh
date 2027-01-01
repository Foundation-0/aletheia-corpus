#!/bin/bash
set -eu
g++ -O3 -std=c++17 -march=native lower.cpp -o lower
mkdir -p lower_runs
for r in 0 1 2; do
 (
 for k in 12 17 19; do
   ./lower sym/${k}_r93.in $((489500+3*k+r)) 550000000 50000 $r lower_runs/${k}_$r >lower_runs/${k}_$r.log
 done
 )&
done
wait
