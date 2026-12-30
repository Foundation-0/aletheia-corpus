#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES='' HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
mkdir -p r4
"$py" -I -B run_r4.py > r4/standard.stdout
"$py" -I -O -B run_r4.py > r4/optimized.stdout
"$py" -I -B -W error run_r4.py > r4/warnings.stdout
cmp r4/standard.stdout r4/optimized.stdout
cmp r4/standard.stdout r4/warnings.stdout
sha256sum r4/*.stdout | tee r4/PARITY.sha256
cat r4/standard.stdout
