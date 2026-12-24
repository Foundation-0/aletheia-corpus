#!/usr/bin/env bash
# Reproduce all core claims. E2 at n=8 (13.1M graphs) is sharded 14 ways; total runtime ~5 min on 16 cores.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
gcc -O2 -o v1_dp v1_dp.c
gcc -O3 -o e1_exhaust e1_exhaust.c
python3 -I make_certs.py
./v1_dp certs.txt
python3 -I v2_cycles.py certs.txt
for nk in "3 3" "3 4" "4 6" "4 7" "5 9" "5 10" "6 11" "6 12" "7 14" "7 15" "8 17" "8 18"; do ./e1_exhaust $nk; done
for nk in "3 3" "4 6" "5 9" "5 10" "6 11" "6 12" "7 14" "7 15"; do python3 -I e2_exhaust.py $nk; done
for s in $(seq 0 13); do python3 -I e2_exhaust.py 8 18 $s 14 > /tmp/e2_642_$s.txt & done; wait
cat /tmp/e2_642_*.txt | awk '{t+=substr($4,7); g+=substr($5,6)} END {print "n=8 k=18 E2 total=" t " good=" g}'
