#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dest="${1:?Supply a new directory for replication}"
mkdir -- "$dest"
mkdir -p "$dest/raw/fresh"
cp -r inputs "$dest/"
cp *.py *.cu *.sh PROTOCOL.md REPRODUCE.md DATA.md MODELS.json STEM_FAULTS.json .gitignore "$dest/"
cd "$dest"
bash compile.sh
python3 -I -B register55.py
./guard.sh fit_instruct
./guard.sh fit_base
python3 -I -B lock55.py lock
python3 -I -B lock55.py open
./evaluate55.sh
python3 -I -B clean55.py
python3 -I -B compact_bpe55.py
python3 -I -B publish55.py
