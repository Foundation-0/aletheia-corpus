#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dest=${1:?specify a new sibling directory}
test "$(realpath "$(dirname "$dest")")" = "$(realpath ..)"
mkdir "$dest"
mkdir "$dest/raw"
cp -- *.py *.sh *.cu PROTOCOL.md REPRODUCE.md MODELS.json SHADOW.json "$dest/"
cp -- raw/shadow_id.* "$dest/raw/"
cd "$dest"
bash compile.sh
python3 -I -B diagnostic54.py
python3 -I -B stem_audit54.py
./guard.sh shadow_strict
python3 -I -B register54.py
./guard.sh fit_instruct
./guard.sh fit_base
python3 -I -B lock54.py lock
python3 -I -B lock54.py open
./evaluate54.sh
python3 -I -B clean54.py
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B publish54.py
