#!/bin/bash
set -eu
g++ -O3 -std=c++17 -march=native tight.cpp -o tight
mkdir -p bridges
files=(96.in drop*.in short95.in chains/*_before.in)
for i in "${!files[@]}"; do
  ./tight "${files[i]}" $((489600+i)) 900 "tight_paths/$i.json"
done
