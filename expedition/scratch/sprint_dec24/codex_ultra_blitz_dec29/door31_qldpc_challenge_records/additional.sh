#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHON_CPU_COUNT=2 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export QLDPC_BOARD_CACHE="$PWD/.cli-memo"
root=$PWD
py=$root/official/.venv/bin/python
for slug in 13-9-2 9-5-2-b 18-6-3 21-7-3 21-9-3-b 76-13-5; do
 cd "$root/.runs/$slug"
 r=$root/receipts/$slug
 runextra(){
     tag=$1
     shift
     printf '%q ' "$@" >"$r/$tag.cmd"
     echo >>"$r/$tag.cmd"
     rc=0
     "$@" >"$r/$tag.log" 2>&1 || rc=$?
     echo "$rc" >"$r/$tag.rc"
     echo "$slug $tag $rc"
 }
 runextra budget_ci "$py" verify/ci_gate_budget.py pin/main
 if [[ "$slug" == "13-9-2" ]]; then
    runextra full_13 "$py" "$root/.trusted/verify/verify_all.py" --root "$PWD" --ler-base pin/main --circuit-base pin/main --jobs 2 --circuit-jobs 2
 fi
 runextra trusted_board "$py" "$root/.trusted/verify/verify_all.py" --root "$PWD" --ler-base pin/main --circuit-base pin/main --board-base pin/main --jobs 2 --circuit-jobs 2
done
