#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES=""
mkdir -p results
verify_mode() {
    local name=$1
    shift
    python "$@" verify_door35_fmm.py > "results/${name}.txt"
}
verify_mode isolated -I -B &
p1=$!
verify_mode optimized -I -O -B &
p2=$!
verify_mode warnings -I -B -W error &
p3=$!
failure=0
for pid in "$p1" "$p2" "$p3"; do
    wait "$pid" || failure=1
done
if [[ $failure != 0 ]]; then exit 1; fi
cmp results/isolated.txt results/optimized.txt
cmp results/isolated.txt results/warnings.txt
sha256sum results/{isolated,optimized,warnings}.txt > results/R4.sha256
cat results/R4.sha256
tail -1 results/isolated.txt
check_auxiliary() {
    local name=$1
    shift
    {
        python "$@" inspect_results.py
        python "$@" verify_circuits.py
        sha256sum results/statistics.csv results/comparisons.csv results/bounds.csv
    } > "results/aux-${name}.txt"
}
check_auxiliary isolated -I -B
check_auxiliary optimized -I -O -B
check_auxiliary warnings -I -B -W error
cmp results/aux-isolated.txt results/aux-optimized.txt
cmp results/aux-isolated.txt results/aux-warnings.txt
sha256sum results/aux-{isolated,optimized,warnings}.txt >> results/R4.sha256
cat results/aux-isolated.txt
