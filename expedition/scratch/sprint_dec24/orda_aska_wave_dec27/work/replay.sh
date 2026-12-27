#!/bin/bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
cd "$(dirname "$0")"
for suite in provenance rays hubs operators rounding gates; do
    printf '\n[%s]\n' "$suite"
    python3 -I -B "$suite.py"
done
printf '\n[WD-CSD]\n'
python3 -I -B src/verify_v5_1_exact_bound.py | cmp - wd_exact.txt
printf 'Five CPU suites match wd_exact.txt byte for byte.\n'
