#!/bin/bash
# run.sh tag 'seed expression' : capped float run (NN=density)
t=$1; shift; cd "$(dirname "$0")"
export PHS=${PHS-1}
OPENBLAS_NUM_THREADS=1 NN=${NN:-1.0} TOL=${TOL:-1e-4} TH=${TH:-4} CAP=${CAP:-90} systemd-run --user --scope -q -p MemoryMax=${MEM:-4G} -p MemorySwapMax=0 timeout $(( ${CAP:-90} + 60 )) $HOME/.venvs/aletheia-gpu/bin/python3 -u ${SCRIPT:-s1.py} $t "$@" > log/$t.log 2>&1
{ head -1 log/$t.log; tail -1 log/$t.log; } | cut -c1-400
