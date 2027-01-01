#!/bin/bash
set -eu
g++ -O3 -std=c++17 -march=native deeper.cpp -o deeper
mkdir -p deep
for h in 0 1; do
 (
 for k in 12 17 19; do
   ./deeper sym/${k}_r93.in $((489700+k*2+h)) 550000000 141 $((1+h)) 810 0 $h deep/${k}_$h >deep/${k}_$h.log
 done
 )&
done
wait
