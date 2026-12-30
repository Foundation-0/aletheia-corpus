#!/bin/bash
repo=$1; h=$(cd "$(dirname "$0")" && pwd); shift
bash $h/e2e_parallel.sh "$repo" $h/e2e_O -I -O -B & taskset -c 15 python3 -I -B $h/extra/mathlib_check.py "$repo" "$@" > $h/extra/mathlib.txt 2>&1 & 
taskset -c 15 python3 -I -B $h/extra/forged_locks.py "$repo" $h/extra/forged > $h/extra/forged.txt 2>&1 & wait
