#!/usr/bin/env bash
# CPU-only replay. Each Python mode runs in its own scratch copy; every output must equal the shipped file.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export CUDA_VISIBLE_DEVICES=""
SRC=$PWD; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
T0=$(realpath ../eim1_visual_timing)
if grep -nE '^\s*assert\b' ./*.py; then echo 'bare assert'; exit 1; fi
OUT="frozen_fit.json results.json predictions_v2.csv lono.json"
mode() {  # name, flags
    mkdir -p "$D/$1/v2"; ln -s "$T0" "$D/$1/eim1_visual_timing"
    cp ./*.py ./*.gz PREREGISTRATION.md $OUT "$D/$1/v2/"
    for s in fit_train validate theorem2_banks posthoc lono; do nice python3 $2 "$D/$1/v2/$s.py" > "$D/$1/$s.txt"; done
    for f in $OUT; do cmp "$SRC/$f" "$D/$1/v2/$f"; done
}
g++ -std=c++20 -O2 -Wall -Wextra -Werror test_branchless_ptx_synth.cpp -o "$D/t" & c=$!
mode isolated '-I -B' & a=$!; mode optimized '-I -O -B' & o=$!; mode werror '-I -B -W error' & w=$!
wait $c; wait $a; wait $o; wait $w
"$D/t" "$T0"/step0b_static_cp_async/{programs,measured_static}.csv > "$D/cpp.txt"
for s in fit_train validate theorem2_banks posthoc lono; do
    cmp "$D/isolated/$s.txt" "$D/optimized/$s.txt"; cmp "$D/isolated/$s.txt" "$D/werror/$s.txt"
done
cat "$D"/isolated/{validate,theorem2_banks,posthoc,lono}.txt "$D/cpp.txt" > r4_stdout.txt
echo "R4 3/3 modes identical, regenerated files match, stdout sha256 $(sha256sum < r4_stdout.txt | cut -d' ' -f1)"
