#!/usr/bin/env bash
# Run in a fresh working copy after checking the archived results.
set -euo pipefail
cd "$(dirname "$0")"
: "${PYTHON:?}" "${WORK:?}" "${BASE:?}" "${V1:?}" "${CODE_DATA:?}" "${HF_HUB_CACHE:?}" "${GUARD:?}"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 TOKENIZERS_PARALLELISM=false
test ! -e results/freeze.sha256
mkdir -p results "$WORK"
"$PYTHON" -I -B prepare.py
for stage in teacher controls jacobi gs90 gs100 select; do bash guard.sh "$stage"; done
"$PYTHON" -I -B freeze.py
"$PYTHON" -I -B overlap.py
for stage in reference parity arms cold local decode; do bash guard.sh "$stage"; done
"$PYTHON" -I -B decision.py
