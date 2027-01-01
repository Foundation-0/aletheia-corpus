#!/bin/bash
set -euo pipefail
bin=$(mktemp)
trap 'rm -f "$bin"' EXIT
g++ -O3 -march=native -std=c++17 audit/dual.cpp -ljson-c -o "$bin"
"$bin"
