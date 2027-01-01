#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
ulimit -Sv 262144
TIMEFORMAT='  CPU user %3U s, system %3S s'
for source in sweeps/field.c miracle_w3b_legendre.c miracle_w3b_semigroups.c sweeps/ternary.c miracle_w3b_switches.c; do
    printf '\n%s\n' "$source"
    gcc -std=c11 -O3 -Wall -Wextra -pedantic -Werror "$source" -o "$build/check"
    time "$build/check"
done
