#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p receipts
py=official/.venv/bin/python
"$py" -I -B - <<'PY' > receipts/independent-source.txt
import ast,hashlib,pathlib
data=pathlib.Path('verify_door31_qldpc.py').read_bytes()
tree=ast.parse(data)
if any(isinstance(node,ast.Assert) for node in ast.walk(tree)):
    raise ValueError('bare assertion')
print('AST scan OK, zero bare assertions')
print('Verifier SHA-256',hashlib.sha256(data).hexdigest())
PY
run_verifier(){
    local name=$1
    shift
    printf '%q ' "$py" "$@" verify_door31_qldpc.py >"receipts/$name.cmd"
    echo >> "receipts/$name.cmd"
    local status=0
    "$py" "$@" verify_door31_qldpc.py > "receipts/$name.log" 2>&1 || status=$?
    echo "$status" > "receipts/$name.rc"
    tail -1 "receipts/$name.log"
    return "$status"
}
run_verifier isolated -I -B
run_verifier optimized -I -O -B
run_verifier warnings -I -B -W error
"$py" - <<'PY'
from pathlib import Path
logs=[Path('receipts',s+'.log').read_text().splitlines()[1:] for s in ['isolated','optimized','warnings']]
if not logs[0]==logs[1]==logs[2]:raise ValueError('mode discrepancy')
print('R4: three matching result sets')
PY
