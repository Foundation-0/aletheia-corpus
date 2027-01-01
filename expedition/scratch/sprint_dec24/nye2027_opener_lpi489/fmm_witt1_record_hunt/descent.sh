#!/bin/bash
set -eu
mkdir -p descent bin
for name in circuit hensel descent_path; do g++ -std=c++20 -O3 -march=native "$name.cpp" -o "bin/$name"; done
g++ -std=c++17 -O3 -march=native drop/walk.cpp -o bin/walk
for r in 12 17 19; do bin/walk drop/sym/${r}_r96.in $((489600+r)) 100000000 50 0 180 0 0 descent/w$r >descent/w$r.log; done
python3 prep_more.py
bin/descent_path >descent/path.json
for f in descent/w17_r*.in drop/sym/17_r96.in; do
  bin/circuit "$f" "descent/$(basename "$f" .in)_J.json" 1 5 5 5
  bin/hensel "$f" "descent/$(basename "$f" .in)_Z.json" 20
done > descent/hensel.log
for f in proofs/*.in; do bin/circuit "$f" "${f%.in}.json" 500 5 5 5 >"${f%.in}.log";done
