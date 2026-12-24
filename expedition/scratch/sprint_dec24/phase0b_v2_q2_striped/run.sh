#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TOKENIZERS_PARALLELISM=false
unset TRITON_INTERPRET
guard=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py
echo "a0c0136dfe1e7778cf6f2a79920630365de5acb275c95594d42d2bb2d9305956  $guard" | sha256sum -c -
time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B live.py "$1"
