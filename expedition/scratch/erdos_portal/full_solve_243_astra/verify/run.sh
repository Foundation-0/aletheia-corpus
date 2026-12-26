#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for i in 1 2 3; do
    case "$i" in
        1) opts=(-I -B) ;;
        2) opts=(-I -O -B) ;;
        3) opts=(-I -B -W error) ;;
    esac
    for script in enumerate characters; do
        timeout -k 5 30 python3 "${opts[@]}" "$script.py" > "$work/$script.$i"
        cmp "$work/enumerate.1" "$work/$script.$i"
        printf '%s %s ' "$script" "${opts[*]}"
        sha256sum < "$work/$script.$i"
    done
done
tail -n 1 "$work/enumerate.1"
test -z "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print)"
