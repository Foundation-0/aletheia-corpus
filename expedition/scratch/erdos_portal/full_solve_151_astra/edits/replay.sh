#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d ./replay.XXXXXXXX)"
trap 'rm -f -- "$tmp/edit" "$tmp/support" "$tmp/edit.tsv" "$tmp/equality.tsv" "$tmp/support.tsv"; rmdir "$tmp"' EXIT
timeout -k 5 20 python -I -B equality.py > "$tmp/equality.tsv"
cmp equality.tsv "$tmp/equality.tsv"
timeout -k 5 30 g++ -O3 -march=native -Wall -Wextra -std=c++17 edit.cpp -o "$tmp/edit"
timeout -k 5 90 "$tmp/edit" > "$tmp/edit.tsv"
cmp edit.tsv "$tmp/edit.tsv"
timeout -k 5 30 g++ -O3 -march=native -fopenmp -Wall -Wextra -std=c++17 support.cpp -o "$tmp/support"
timeout -k 5 240 "$tmp/support" 10 > "$tmp/support.tsv"
cmp support.tsv "$tmp/support.tsv"
echo 'All tables match'
