#!/bin/bash
# fs.sh tag seeds2 : capped float solve of the PH-reduced final family
cd "$(dirname "$0")"
OPENBLAS_NUM_THREADS=1 TOL=${TOL:-1e-4} TH=${TH:-2} CAP=${CAP:-300} systemd-run --user --scope -q -p MemoryMax=${MEM:-2G} -p MemorySwapMax=0 ~/.venvs/aletheia-gpu/bin/python3 -u final2.py solve $1 "dict(m=S2('$2','m'),t=S2('$2','t'))" > log/$1.log 2>&1
echo "$1 $(grep -E '^seeds|^orbits' log/$1.log | cut -c1-60 | tr '\n' ' ') $(tail -1 log/$1.log)"
