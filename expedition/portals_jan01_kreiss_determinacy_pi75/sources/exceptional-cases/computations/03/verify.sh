#!/bin/sh
# Run in a temporary directory to preserve the reference tables.
set -eu
source_dir=$(CDPATH= cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
: "${GAP3:?Set GAP3 to the absolute path of the GAP3 launcher with CHEVIE}"
"$GAP3" -b -q < "$source_dir/characters.g" >characters.txt 2>&1
"$GAP3" -b -q < "$source_dir/relative.g" >relative.log 2>&1
grep -q 'ALL TESTS PASSED' characters.txt
grep -q 'ALL TESTS PASSED' relative.log
python3 "$source_dir/check_relations.py" > relations.log
for f in characters.txt relative.log elliptic3.tsv relations.log
do
    cmp "$source_dir/$f" "$f"
done
echo "PASS: character data, branching, F4 relative characters, 40 residuals"
