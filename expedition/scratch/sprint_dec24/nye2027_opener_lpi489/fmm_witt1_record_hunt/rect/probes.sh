#!/usr/bin/env bash
set -euo pipefail
g++ -O3 -march=native -Wall -Wextra probe_certs.cpp -o probe_certs
for parity in 0 1; do
(
 k=0
 for f in runs/r1_*.in; do
  ((++k))
  if (( k%2==parity )); then
   ./probe_certs "$f" $((916+k)) 125000000 25000 runs/probe$k > runs/probe$k.log
   gzip -nf runs/probe$k.jsonl
  fi
 done
) &
done
wait
