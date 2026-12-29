#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
P="$HOME/.venvs/aletheia-gpu/bin/python3"
mkdir -p results
"$P" -I -B common.py
"$P" -I -B corpus.py
bash guard.sh suite train
bash verify.sh
