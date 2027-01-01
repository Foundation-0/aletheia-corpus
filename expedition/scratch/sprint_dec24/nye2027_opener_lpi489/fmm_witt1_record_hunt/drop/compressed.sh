#!/bin/bash
set -eu
g++ -O3 -std=c++17 -march=native compressed.cpp -o compressed
mkdir -p compressed_paths
files=(96.in drop*.in short95.in chains/*_before.in)
for i in "${!files[@]}"; do
  ./compressed "${files[i]}" $((489600+i)) 1250 "compressed_paths/$i.json"
done
