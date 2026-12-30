#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test ! -e PREREGISTRATION.json
mkdir -p raw
./compile.sh
python3 -I -B register52.py
./guard.sh fit_instruct
./guard.sh fit_base
python3 -I -B lock52.py lock
python3 -I -B lock52.py open
python3 -I -B register_density.py
for item in test_instruct test_base live_winner serve_winner density_load; do
    ./guard.sh "$item"
done
CUDA_VISIBLE_DEVICES="" LC_ALL=C PYTHONDONTWRITEBYTECODE=1 python3 -I -B publish52.py
