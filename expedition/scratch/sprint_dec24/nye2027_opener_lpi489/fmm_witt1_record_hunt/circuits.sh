#!/bin/bash
set -eu
g++ -std=c++20 -O3 -march=native circuit.cpp -o bin/circuit
bin/circuit rect/runs/r1_445_0_0001.in proofs/445first.json 200 4 4 5
printf '%s\n' inputs/*.in | xargs -n1 -P2 bash -c 'f=$(basename "$1" .in); bin/circuit "$1" "proofs/$f.json" 500 5 5 5 >"proofs/$f.log"' _
