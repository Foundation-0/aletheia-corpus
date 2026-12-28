#!/usr/bin/env bash
# Run from the directory containing this script.
set -eu
g++ -std=c++20 -O3 -march=native -mprefer-vector-width=512 -pthread -Wall -Wextra count.cpp -lgmpxx -lgmp -o count
./count 12 3 >computed.txt 2>cache.txt
diff -u <(sort computed.txt) <(sort ../../deliverable/receipts/12.txt)
