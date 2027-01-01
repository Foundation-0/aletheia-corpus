#!/usr/bin/env bash
set -euo pipefail
mkdir -p scratch
g++ -O3 -march=native -std=c++17 -DTRACE445 walk.cpp -o trace445
./trace445 20274450 70109709 0 23 191 96 5000000 scratch/trace 2 <445.in >scratch/trace.log
g++ -O3 -march=native -std=c++17 -Wall -Wextra tracecheck.cpp -o tracecheck
./tracecheck |tee tracecheck.log
gzip -nf 445.path.json
