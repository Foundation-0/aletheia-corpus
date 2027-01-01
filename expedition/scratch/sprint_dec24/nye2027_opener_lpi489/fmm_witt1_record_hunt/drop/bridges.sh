#!/bin/bash
set -eu
g++ -O3 -std=c++17 -march=native bridge.cpp -o bridge
mkdir -p bridges
files=(96.in drop*.in short95.in chains/*_before.in)
for i in "${!files[@]}"; do
  ./bridge "${files[i]}" $((489600+i)) 2400 "bridges/$i.json"
done
