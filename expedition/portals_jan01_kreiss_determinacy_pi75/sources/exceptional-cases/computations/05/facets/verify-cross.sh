#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
four="$(cd "$1" && pwd)"
all="$(cd "$2" && pwd)"
work="$(mktemp -d)"
echo "working in $work" >&2
cd "$work"
cmp "$four/A7r" "$all/A7r"
for p in 1000003 1000033;do
 g++ -O3 -std=c++17 -ftrapv -DPRIME=$p "$src/billey.cpp" -o bill
 ./bill E7 >A7bill
 cmp A7bill "$all/A7r"
done
g++ -O3 -std=c++17 -ftrapv "$src/weyl.cpp" -o weyl
cat "$four"/{m4left,m4rays} "$all"/{thin2,disjoint.rows} | ./weyl >weyl.log
cmp weyl.log "$src/../logs/weyl.log"
./weyl <"$all/final.rows" >final-weyl.log
cmp final-weyl.log "$src/../logs/final-weyl.log"
