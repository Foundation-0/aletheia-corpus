#!/bin/bash
set -eu
mkdir -p bridges bin
g++ -std=c++20 -O3 -march=native bridge.cpp -o bin/bridge
for f in inputs/*.in; do bin/bridge "$f" drop/sym/17_r96.in 5 5 5 "bridges/$(basename "$f" .in).json"; done
for f in rect/445{,z}.in rect/runs/r1_445_0_0001.in;do bin/bridge "$f" literature/4x4x5.in 4 4 5 "bridges/$(basename "$f" .in).json";done
for i in 47 49;do { echo "$i 16 16 16"; cat "four/seed$i.txt"; } > "bridges/$i.in";done
bin/bridge bridges/47.in bridges/49.in 4 4 4 bridges/444.json
