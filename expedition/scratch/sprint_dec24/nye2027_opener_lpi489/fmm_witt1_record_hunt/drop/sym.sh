#!/bin/bash
set -eu
g++ -O3 -std=c++17 -march=native cyclic.cpp -o cyclic
mkdir -p sym
for r in 0 1 2; do
 (
 for ((k=1+r;k<=75;k+=3)); do
   ./cyclic 01210 $((489400+k)) 100000000 50000 93 sym/$k >sym/$k.log
 done
 )&
done
wait
