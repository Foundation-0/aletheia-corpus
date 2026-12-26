#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
score() {
    local file=$1 rc=0
    shift
    "$py" -I "$@" score_step0b.py > "$file" || rc=$?
    if ((rc==1)); then
        grep -qx STEP0B_CP_ASYNC_STATIC=FAIL "$file"
    elif ((rc==0)); then
        grep -qx STEP0B_CP_ASYNC_STATIC=PASS "$file"
    else
        exit "$rc"
    fi
    echo "$file exit=$rc"
}
score r4_stdout.txt -B
sha256sum measured_{static,fence}.csv predictions.csv pairs.csv reversals.csv exact_scores.json depth.csv speedups.csv > score_files.sha256
score r4_optimized.txt -O -B
sha256sum -c score_files.sha256
score r4_werror.txt -B -W error
sha256sum -c score_files.sha256
cmp r4_stdout.txt r4_optimized.txt
cmp r4_stdout.txt r4_werror.txt
sha256sum r4_{stdout,optimized,werror}.txt
for arm in static fence; do
    status=0
    "$py" -I -B ../dial_compiler_suite/copy_engine_calibrator.py judge "measured_$arm.csv" > "judge_$arm.log" || status=$?
    [[ "$status" == 0 || "$status" == 1 ]]
    grep -Fx "$arm $(cat "judge_$arm.log")" r4_stdout.txt
    echo "$arm standalone exit=$status"
done
