#!/bin/bash
set -euo pipefail
# Run in drop/. Argument "full" also regenerates the long walks and path searches.
compile_cpp() { g++ -O3 -std=c++17 -march=native "$1.cpp" -o "$1"; }
if [[ ${1:-quick} = full ]]; then
    bash run.sh
    ./walk 96.in 100 20000000 50 0 180 0 0 pilot
    bash sym.sh
    bash lower.sh
    bash deeper.sh
    compile_cpp replay
    mkdir -p chains
    for k in 12 17 19; do
        ./replay 01210 $((489400+k)) 100000000 50000 93 chains/$k >chains/$k.log
        cmp chains/${k}_r93.json sym/${k}_r93.json
    done
    compile_cpp small
    ./small >small.moves
    bash compressed.sh >compressed.log
fi
for name in lift profiles witness pathcheck; do compile_cpp "$name"; done
(
for f in sym/*.in; do ./lift "$f" 3 "${f%.in}_Z.json"; done
for f in lower_runs/*.in; do ./lift "$f" 2 "${f%.in}_Z.json"; done
for i in 34 40; do ./witness "sym/${i}_r96.in" "sym/${i}_r96_support.json"; done
) | tee hensel.log
python3 profiles.py | ./profiles | tee profiles.log
python3 stats.py | tee stats.log
PY=${PYTHON:-[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/r96_flip_escape/.venv/bin/python}
"$PY" verify.py | tee verify.log
mkdir -p paths
python3 assemble.py | ./pathcheck | tee pathcheck.log
