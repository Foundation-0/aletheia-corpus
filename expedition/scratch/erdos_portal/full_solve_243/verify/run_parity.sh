#!/bin/sh
# R4 parity: run each verifier 3 times; require identical verdict streams within and across verifiers.
set -u
cd "$(dirname "$0")"
gcc -O2 -Wall -o verifier_b verifier_b.c -lgmp || exit 2
for r in 1 2 3; do
  python3 -B -I verifier_a.py data_243.txt > out_a_$r.txt; echo "A run $r exit=$?"
  ./verifier_b data_243.txt > out_b_$r.txt; echo "B run $r exit=$?"
done
sha256sum out_a_*.txt out_b_*.txt
n=0; for r in 1 2 3; do cmp -s out_a_$r.txt out_b_$r.txt && n=$((n+1)); done
tail -1 out_a_1.txt
echo "R4_PARITY=$n/3"
