#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B rebuild.py
"$py" -I -B mutate_astra42_gpu.py --record
"$py" -I -B seal.py
"$py" -I -B run_r4.py --collect
"$py" -B chart.py
"$py" -B publication.py
"$py" -I -B seal.py
"$py" -I -B run_r4.py
sha256sum -c --strict --quiet SHA256SUMS
