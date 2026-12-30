#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
python3 -I -B mutate_astra44_gpu.py --record
python3 -B chart.py
python3 -B publication.py
python3 -I -B seal.py
python3 -I -B run_r4.py --collect
python3 -I -B seal.py
python3 -I -B run_r4.py
sha256sum --check --strict --quiet SHA256SUMS
