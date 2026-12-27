#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True OPENBLAS_NUM_THREADS=1
v="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c protocol_v3.sha256
"$v" -I -B stage.py
if "$v" -I -B -c 'import json,sys; sys.exit(json.load(open("eval_nvml_receipt.json"))["decision"]["winner"] is None)'; then
    ./guarded.sh smoke staged
    "$v" -I -B evidence.py smoke
    "$v" -I -B report.py card
    ./audit.sh seal
else
    "$v" -I -B report.py
fi
