#!/bin/bash
# go.sh tag U seeds2 : float solve
cd "$(dirname "$0")"; export PYTHONDONTWRITEBYTECODE=1 UU=$2 OPENBLAS_NUM_THREADS=1 TOL=${TOL:-2e-5} TH=${TH:-4} CAP=${CAP:-300}
systemd-run --user --scope -q -p MemoryMax=${MEM:-4G} -p MemorySwapMax=0 ~/.venvs/aletheia-gpu/bin/python3 -u final2.py solve $1 "${4:-dict(m=S2('$3','m'),t=S2('$3','t'))}" > log/$1.log 2>&1
grep -E 'free|RESULT' log/$1.log | cut -c1-300
