#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES=""
python -I -B -W error literature/pin_supplement.py
python -I -B -W error audit/pin_tables.py
python -I -B -W error search.py
python -I -B -W error construct.py > results/build.txt
python -I -B -W error circuits.py
./run_r4.sh
python -I -B -W error verify_closure.py > results/ordered-check.txt
