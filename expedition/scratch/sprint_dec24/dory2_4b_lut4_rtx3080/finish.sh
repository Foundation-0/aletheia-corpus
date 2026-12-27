#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
v="$HOME/.venvs/aletheia-gpu/bin/python3"
bash queue.sh interleave-all
"$v" -I -B analyse.py
"$v" -I -B stage.py
if [[ -f "$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4/model.safetensors" ]]; then
    bash gpu.sh smoke sealed
    "$v" -I -B clean.py
    "$v" -I -B seal.py
    "$v" -I -B report.py
    bash verify.sh
fi
