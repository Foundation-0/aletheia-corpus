#!/usr/bin/env bash
# 3x R4 parity: three interpreter modes, run concurrently, must be byte-identical.
set -u; cd "$(dirname "$0")"; mkdir -p receipts
python3 -I -B verify_nonmonomial_neb.py > receipts/r4_1.txt 2> receipts/r4_1.err & a=$!
python3 -I -O -B verify_nonmonomial_neb.py > receipts/r4_2.txt 2> receipts/r4_2.err & b=$!
python3 -I -B -W error verify_nonmonomial_neb.py > receipts/r4_3.txt 2> receipts/r4_3.err & c=$!
wait $a; ra=$?; wait $b; rb=$?; wait $c; rc=$?
echo "RC: $ra $rb $rc"; sha256sum receipts/r4_[123].txt
[ "$ra$rb$rc" = 000 ] && cmp receipts/r4_1.txt receipts/r4_2.txt && cmp receipts/r4_1.txt receipts/r4_3.txt \
  && [ ! -s receipts/r4_1.err ] && [ ! -s receipts/r4_2.err ] && [ ! -s receipts/r4_3.err ] \
  && echo "R4 PARITY: PASS" || { echo "R4 PARITY: FAIL"; exit 1; }
