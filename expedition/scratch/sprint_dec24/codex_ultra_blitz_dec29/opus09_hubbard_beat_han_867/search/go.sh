#!/bin/bash
# go.sh tag mu args.. : capped run, prints first and last lines
t=$1; shift; cd "$(dirname "$0")/.."
a=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo); [ $a -ge ${NEED:-5} ] || { echo "SKIP $t: only ${a}G available"; exit 3; }
OPENBLAS_NUM_THREADS=1 TOL=${TOL:-3e-5} TH=${TH:-5} CAP=${CAP:-60} timeout $(( ${CAP:-60} + 60 )) $HOME/.venvs/aletheia-gpu/bin/python3 -u search/r1.py $t "$@" > search/log/$t.log 2>&1
{ head -1 search/log/$t.log; tail -2 search/log/$t.log; } | cut -c1-430
