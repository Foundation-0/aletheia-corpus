#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python="$HOME/.venvs/aletheia-gpu/bin/python3"
"$python" -I -B collect_pcie.py
export TMPDIR="$PWD"
g++ -std=c++20 -O3 -Wall -Wextra -Werror verify_predictions.cpp -o verify_predictions
run_score() {
    local file="$1" status=0
    shift
    "$python" -I "$@" score_step0_calibrator.py > "$file" || status=$?
    if [[ "$status" == 1 ]]; then
        grep -qx 'KILL_GATE_TRIPPED / MODEL_MISMATCH' "$file"
    elif [[ "$status" != 0 ]]; then
        exit "$status"
    fi
    echo "$file exit=$status"
}
run_score r4_stdout.txt -B
sha256sum predictions.csv reversals.csv exact_scores.json > score_files.sha256
run_score r4_optimized.txt -O -B
sha256sum -c score_files.sha256
run_score r4_werror.txt -B -W error
sha256sum -c score_files.sha256
cmp r4_stdout.txt r4_optimized.txt
cmp r4_stdout.txt r4_werror.txt
sha256sum r4_stdout.txt r4_optimized.txt r4_werror.txt
