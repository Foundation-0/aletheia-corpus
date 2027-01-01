#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
ulimit -v 1048576
export PYTHONOPTIMIZE=0
TIMEFORMAT='    %3U user + %3S system seconds'
for source in miracle_w3a_flow.c sweep_skew.c; do
    gcc -std=c11 -O3 -march=native -Wall -Wextra "$source" -o "$build/${source%.c}"
done
run_timed() {
    printf '\n== %s ==\n' "$1"
    shift
    time "$@"
}
run_timed 'A | paired atom refinement' python3 -B miracle_w3a_actors.py
run_timed 'A | all relation counts' python3 -B sweep_counts.py
run_timed 'B | signed threshold dynamics' "$build/miracle_w3a_flow"
run_timed 'C | Smith census' python3 -B sweep_smith.py
run_timed 'C | ternary forms' python3 -B miracle_w3a_signed.py
run_timed 'C | discarded order bound' "$build/sweep_skew"
run_timed 'A + C | independent checks' python3 -B sweep_crosscheck.py
printf '\nAll checks passed.\n'
