#!/bin/sh
# Run in a temporary directory to preserve the reference tables.
set -eu
source_dir=$(CDPATH= cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 SAT_ENGINE=cadical195
export SAT_JOBS="${SAT_JOBS:-8}"
unset PYTHONOPTIMIZE
g++ -O3 -std=c++17 -Wall -Wextra -pedantic "$source_dir/uniform.cpp" -o uniform
for rank in 2 4 6 7 8
do
    ./uniform "$rank"
    cmp "$source_dir/rows$rank.tsv" "rows$rank.tsv"
done >uniform.txt
cmp "$source_dir/uniform.txt" uniform.txt
echo "PASS: direct search, all five types"
case "${1:-all}" in
    direct) exit 0 ;;
    compare) cp "$source_dir"/independent*.tsv . ;;
    all)
        for rank in 2 4 6 7 8
        do
            python3 "$source_dir/crosscheck.py" "$rank"
        done >sat.log
        cmp "$source_dir/sat.log" sat.log
        ;;
    *) echo "usage: sh verify.sh [all|direct|compare]" >&2; exit 2 ;;
esac
python3 "$source_dir/compare.py" >comparison.log
cmp "$source_dir/comparison.log" comparison.log
cmp "$source_dir/tighter8.tsv" tighter8.tsv
python3 "$source_dir/crosscheck.py" 8 --replay >replay.log
cmp "$source_dir/replay.log" replay.log
echo "PASS: tuple comparison and additional 65 SAT tests"
