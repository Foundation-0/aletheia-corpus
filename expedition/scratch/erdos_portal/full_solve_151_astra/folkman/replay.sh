#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for test in quotient walkcheck controls
do
    timeout -k 5 100 python -I -B "$test.py" > "$tmp/normal"
    timeout -k 5 100 python -I -O -B "$test.py" > "$tmp/optimized"
    timeout -k 5 100 python -I -B -W error "$test.py" > "$tmp/strict"
    cmp "$tmp/normal" "$tmp/optimized"
    cmp "$tmp/normal" "$tmp/strict"
    cat "$tmp/normal"
done
