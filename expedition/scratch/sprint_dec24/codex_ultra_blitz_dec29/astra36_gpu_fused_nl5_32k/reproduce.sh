#!/usr/bin/env bash
# Run only in a fresh sibling with the archived inputs still in place.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
mkdir -p raw weights
test ! -e raw/experiment_base.run.json
./compile.sh
for label in experiment_base experiment_c experiment_a calibration_fit experiment_cal; do
    ./guard.sh "$label"
done
sha256sum CALIBRATION.md > raw/protocol.sha256
date +%s%N > raw/protocol.ns
for label in retention_all profileops_pair calibration_prose experiment_prose retention_prose fresh_24017 fresh_24043 fresh_24089; do
    ./guard.sh "$label"
done
./finish_gpu.sh
"$py" -I -B rebuild.py
"$py" -I -B mutate_astra36_gpu.py --collect
"$py" -I -B run_r4.py --collect
"$py" -I -B seal.py
"$py" -I -B run_r4.py
sha256sum -c SHA256SUMS
nvidia-smi --query-gpu=memory.used --format=csv
