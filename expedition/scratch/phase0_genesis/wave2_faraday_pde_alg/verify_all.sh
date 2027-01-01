#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
out=$(mktemp -d)
trap 'if [[ -f "$out/check" ]]; then rm -- "$out/check"; fi; rmdir -- "$out"' EXIT
ulimit -v 1048576
for src in miracle_w2a_flow.c flows_controls.c latin_six.c miracle_w2a_latin.c miracle_w2a_graph.c; do
    printf '\n== %s ==\n' "$src"
    test "$(wc -l < "$src")" -lt 60
    gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror "$src" -o "$out/check"
    "$out/check"
done
printf '\nAll checks passed.\n'
