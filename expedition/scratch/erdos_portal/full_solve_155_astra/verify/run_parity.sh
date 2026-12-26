#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
timeout -k 5 60 g++ -std=c++17 -O2 -Wall -Wextra -Werror -pedantic oracle_a.cpp -o "$tmp/oracle_a"
for r in 1 2 3; do
    timeout -k 5 120 "$tmp/oracle_a" sets.txt claims.txt > "a$r.txt"
    echo "A run $r RC=0"
    timeout -k 5 180 python3 -I -B oracle_b.py sets.txt claims.txt > "b$r.txt"
    echo "B run $r RC=0"
    cmp a1.txt "a$r.txt"
    cmp a1.txt "b$r.txt"
done
sha256sum [ab][123].txt
tail -1 a1.txt
echo R4_PARITY=3/3
