#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES="" TRITON_INTERPRET=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B verify.py > cpu.json
"$py" -I -O -B verify.py > optimized.json
"$py" -I -B -W error verify.py > warnings.json
cmp cpu.json optimized.json
cmp cpu.json warnings.json
sha256sum cpu.json optimized.json warnings.json
