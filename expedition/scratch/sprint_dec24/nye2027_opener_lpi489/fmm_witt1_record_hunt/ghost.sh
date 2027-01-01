#!/bin/bash
set -eu
g++ -O3 -march=native -std=c++20 ghost.cpp -o bin/ghost
for f in descent/w17_r{93,94,95}_Z.json descent/17_r96_Z.json; do
python3 -c 'import json,sys;t=json.load(open(sys.argv[1]))["terms"];print(len(t),*(v for a in t for b in a for v in b))' "$f" | bin/ghost "$f" "${f%_Z.json}_ghost.json"
done
