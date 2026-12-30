#!/bin/bash
# rd.sh tag U bits : exact rounding
ulimit -s unlimited 2>/dev/null || ulimit -s $(ulimit -H -s); cd "$(dirname "$0")"; export PYTHONDONTWRITEBYTECODE=1 UU=$2 OPENBLAS_NUM_THREADS=${TH:-4}
systemd-run --user --scope -q -p MemoryMax=5500M -p MemorySwapMax=0 ~/.venvs/aletheia-gpu/bin/python3 -u final2.py round $1 ${3:-40} > log/$1.round 2>&1
tail -3 log/$1.round | cut -c1-400
