#!/usr/bin/env bash
# Regenerate CPU tables, the audit record and the publication.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B rebuild.py
"$py" -I -B mutate_astra40_gpu.py --record
"$py" -I -B chart.py
"$py" -I -B seal.py
"$py" -I -B run_r4.py --collect
"$py" -I -B publication.py
"$py" -I -B seal.py
"$py" -I -B run_r4.py
sha256sum --check --strict --quiet SHA256SUMS
