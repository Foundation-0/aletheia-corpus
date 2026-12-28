#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
out=$(head -n1 execution.txt)
prev=../../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src
src=../../lpi411_observer_medium_deconvolution
sha256sum --quiet -c "$out/inputs.sha256"
python3 -I -B package.py "$out" "$prev"
python3 -I -B verify_frozen.py "$src" "$out" "$prev" > launcher.diff
python3 -I -B figure.py
python3 -I -B ../deliverable/src/verify_cpu.py > ../deliverable/results/summary.json
python3 -I -B strike11.py "$out"
