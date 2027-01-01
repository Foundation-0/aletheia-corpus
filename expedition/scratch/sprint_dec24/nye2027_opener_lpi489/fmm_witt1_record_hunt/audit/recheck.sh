#!/bin/bash
set -euo pipefail
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -r rect four drop inputs literature "$tmp"
cd "$tmp"
case $1 in
rect) cd rect; bash check.sh; cmp search_summary.json "$root/rect/search_summary.json"; g++ -O3 -std=c++17 tracecheck.cpp -o tracecheck; ./tracecheck; gzip -dc "$root/rect/445.path.json.gz" | cmp - 445.path.json;;
four) cd four; for x in check graph spectrum solve ceiling;do
g++ -std=c++20 -O3 -march=native "$x.cpp" -o "$x"
case $x in
check) ./check ;;
graph) ./graph >new; cmp new "$root/four/graph.json"; for f in vertices components;do cmp "$f.jsonl" "$root/four/$f.jsonl";done;;
spectrum) ./spectrum >new; cmp new "$root/four/spectrum.json";;
ceiling) ./ceiling independent >new; cmp new independent.jsonl;;
esac; done;;
drop) python3 "$root/literature.py"; cd drop; export PYTHON=${PYTHON:-"$root/../../grok47_blitz_lpi482/r96_flip_escape/.venv/bin/python"}; bash reproduce.sh; g++ -std=c++17 -O3 schedule.cpp -o schedule; python3 schedule.py | ./pathcheck | tee new; cmp new combined.log;;
esac
echo PASS
