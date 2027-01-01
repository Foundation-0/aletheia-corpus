#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d ./.verify.XXXXXXXX)
trap 'if test -f "$tmp/check"; then unlink "$tmp/check"; fi; rmdir "$tmp"' EXIT
for src in miracle_w2b_a.c miracle_w2b_b.c miracle_w2b_c.c
do
    test "$(wc -l < "$src")" -lt 60
    gcc -O3 -march=native -std=c11 "$src" -o "$tmp/check"
    "$tmp/check"
done
python3 -I -B a_exact.py
