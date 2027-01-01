#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for src in miracle_1.py miracle_2.c miracle_3.c; do
    lines=$(wc -l < "$src")
    test "$lines" -lt 60
    if [[ "$src" == *.c ]]; then
        gcc -std=c11 -Wall -Wextra -O3 "$src" -o "$tmp/replay"
        "$tmp/replay" > "${src%.*}.log"
    else
        python3 "$src" > "${src%.*}.log"
    fi
    printf '%s %s lines exit=0\n' "$src" "$lines"
done
