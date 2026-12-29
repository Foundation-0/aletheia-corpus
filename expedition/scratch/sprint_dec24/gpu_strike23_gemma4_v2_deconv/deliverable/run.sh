#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1
: "${PRIOR:?prior deliverable directory required}"
: "${CODE_TRAIN:?training parquet directory required}"
P="$HOME/.venvs/aletheia-gpu/bin/python3"
mkdir -p results
test ! -e results/freeze.sha256
test ! -e "$HOME/.cache/gemma-e4b-refit"
sha256sum PROTOCOL.md >results/protocol.sha256
"$P" -I -B prepare.py
bash scales.sh
bash tables.sh
"$P" -I -B lock.py
bash measure.sh
