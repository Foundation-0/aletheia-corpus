#!/bin/sh
# R4 parity: run each oracle 3 times; require identical canonical outputs within and across oracles.
set -u
cd "$(dirname "$0")"
gcc -O2 -Wall -Wextra -o oracle_a oracle_a.c || exit 2
for r in 1 2 3; do
  timeout -k 5 120 ./oracle_a claims_155.txt > out_a_$r.txt; echo "A run $r exit=$?"
  PYTHONDONTWRITEBYTECODE=1 timeout -k 5 900 python3 -B -I oracle_b.py claims_155.txt > out_b_$r.txt; echo "B run $r exit=$?"
done
sha256sum out_a_*.txt out_b_*.txt
n=0; for r in 1 2 3; do cmp -s out_a_$r.txt out_b_$r.txt && n=$((n+1)); done
tail -1 out_a_1.txt
echo "R4_PARITY=$n/3"
