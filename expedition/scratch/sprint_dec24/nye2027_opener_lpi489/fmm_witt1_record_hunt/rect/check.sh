#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -std=c++17 -O3 -march=native -Wall -Wextra verify.cpp -ljson-c -lz -o verify
./verify | tee verify.log
./verify 345.in.sign.json 355.in.sign.json 455.in.sign.json 455.in.json 445z.seed.json 445.in.json | tee verifyseeds.log
./verify runs/r[12]*.in.json | tee verify445.log
./verify runs/probe*.jsonl.gz | tee verifyprobe.log
python3 summarize.py | tee counts.log
