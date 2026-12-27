#!/bin/sh
# Run both suites in three isolated Python modes at once and compare the bytes.
# Usage: sh run_modes.sh [python3]
set -u
here=$(cd "$(dirname "$0")" && pwd)
py=${1:-python3}
CUDA_VISIBLE_DEVICES=""; export CUDA_VISIBLE_DEVICES
pids=""
one() { # directory script stem
    d=$here/$1
    "$py" -I -B "$d/$2" > "$d/results/$3.default.json" 2> "$d/results/$3.default.err" & pids="$pids $!"
    "$py" -I -O -B "$d/$2" > "$d/results/$3.O.json" 2> "$d/results/$3.O.err" & pids="$pids $!"
    "$py" -I -B -W error "$d/$2" > "$d/results/$3.Werror.json" 2> "$d/results/$3.Werror.err" & pids="$pids $!"
}
one statement_bound_cert run_exp1_suite.py exp1
one versioned_evidence_board model_check_board.py board
bad=0
for p in $pids; do wait "$p" || bad=1; done
for stem in statement_bound_cert/results/exp1 versioned_evidence_board/results/board; do
    for mode in default O Werror; do
        [ -s "$here/$stem.$mode.err" ] && { echo "stderr output: $stem.$mode"; bad=1; }
        rm -f "$here/$stem.$mode.err"
        cmp "$here/$stem.default.json" "$here/$stem.$mode.json" || bad=1
    done
    (cd "$here" && sha256sum "$stem.default.json" "$stem.O.json" "$stem.Werror.json")
done
[ "$bad" -eq 0 ] && echo "PASS: exit 0, empty stderr and identical bytes in all three modes"
exit "$bad"
