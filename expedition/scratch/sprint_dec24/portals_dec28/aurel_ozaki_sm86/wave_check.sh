#!/bin/bash
set -eu
export TMPDIR="$PWD/work" CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2
p="$HOME/.venvs/aletheia-gpu/bin/python3"
for opts in '-I -O -B' '-I -B -W error'; do
    "$p" $opts deliverable/wave.py > work/wave_check.jsonl
    cmp deliverable/wave.jsonl work/wave_check.jsonl
    echo "wave identical $opts"
done
