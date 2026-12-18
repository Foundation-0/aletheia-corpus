#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'if test -f "$tmp/block"; then unlink "$tmp/block"; fi; rmdir "$tmp"' EXIT
timeout -k 5 60 g++ -O2 -std=c++17 -Wall -Wextra -Werror -pedantic block.cpp -o "$tmp/block"
for r in 1 2 3; do
  timeout -k 5 120 "$tmp/block" test.txt > "block$r.txt"
  timeout -k 5 120 python3 -I -B moves.py test.txt > "moves$r.txt"
  cmp block1.txt "block$r.txt"
  cmp block1.txt "moves$r.txt"
done
sha256sum block[123].txt moves[123].txt
cat block1.txt
echo R4_PARITY=3/3
