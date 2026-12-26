#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 FLA_TILELANG=0
py=$HOME/.venvs/aletheia-gpu/bin/python3
"$py" -I -B verify_dory2_v7_exact.py > cpu.log
"$py" -I -O -B verify_dory2_v7_exact.py > cpu_opt.log
"$py" -I -B -W error verify_dory2_v7_exact.py > cpu_warn.log
cmp cpu.log cpu_opt.log
cmp cpu.log cpu_warn.log
cat cpu.log
