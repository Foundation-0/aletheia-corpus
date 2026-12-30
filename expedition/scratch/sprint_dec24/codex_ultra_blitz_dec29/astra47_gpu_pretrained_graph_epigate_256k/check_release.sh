#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
sha256sum --check --strict --quiet SHA256SUMS
python3 -I -B verify_astra47_gpu.py
python3 -I -B mutate_astra47_gpu.py
