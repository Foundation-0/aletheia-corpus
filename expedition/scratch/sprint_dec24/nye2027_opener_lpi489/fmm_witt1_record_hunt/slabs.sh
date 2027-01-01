#!/bin/bash
set -eu
mkdir -p slabs bin
g++ -std=c++20 -O3 -march=native slabs.cpp -o bin/slabs
printf '%s\n' inputs/*.in | xargs -n1 -P2 bash -c 'f=$(basename "$1" .in); bin/slabs "$1" "slabs/$f.jsonl" >"slabs/$f.log"' _
