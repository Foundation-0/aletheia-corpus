#!/bin/bash
set -euo pipefail
bin=$(mktemp)
trap 'rm -f "$bin"' EXIT
g++ -O3 -march=native -std=c++17 audit/rows.cpp -o "$bin"
python3 audit/rows.py | "$bin"
