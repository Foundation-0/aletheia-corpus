#!/usr/bin/env bash
# Optional reconstruction. The fast independent proof check only needs verify.sh.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
here=$(cd -- "$(dirname -- "$0")" && pwd)
input=$(realpath "${1:?Pass the pinned L4 submission/decomp.json}")
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cd "$temp"
python3 "$here/prepare.py" "$here/../door18_tensor_complexity_fmm/schemes.json" "$input"
g++ -std=c++20 -O3 -march=native "$here/walk.cpp" -o walk
mkdir bin
# Replay only up to the winning event. Positions of earlier drops are deterministic.
pids=()
run_walk() {
  local seedfile=$1
  shift
  ./walk "$@" < "$seedfile" > "$3.log" &
  pids+=("$!")
}
run_walk freshZ22 0 895222 sZ22-2 2700 -2 21 2563
run_walk freshF24 0 895324 sF24-3 4050 -3 22 2447
run_walk freshF24 0 669245 sF24-5 880 -3 21 32793
run_walk O290 0 25292 O29-2 6000 3 28 909
run_walk freshZ22 2 5802 bin/Z22_1151 1000 -2 21 10
run_walk O293 3 28293 mO293 4000 2 28 350
for pid in "${pids[@]}"; do wait "$pid"; done
export PYTHONPATH="$here"
python3 - <<'PY'
import json
from basis import read,write,optimize_z,zroots,compact_opt
from shorten import shrink,cost,raw,compare
from pathlib import Path
write('smallsZ22-2.21',optimize_z(read('sZ22-2.21'),zroots()))
for group,output,L in [('O','M24bc',json.loads(Path('D.json').read_text())['O24']),
                        ('F','G20bc',json.loads(Path('F20.json').read_text()))]:
    B=shrink(compact_opt(L,group))
    for i in range(4):
        C=shrink(compact_opt(B,group))
        compare(raw(C),raw(B))
        if cost(raw(C))>=cost(raw(B)):break
        B=C
    Path(output+'.json').write_text(json.dumps(B))
PY
python3 "$here/build.py"
cmp schemes_door25.json "$here/schemes_door25.json"
echo 'All released coefficients and schedules reproduced.'
