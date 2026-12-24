#!/bin/bash
# CPU-only kernel verification plus independent replay of recorded evidence.
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES=""
bash verify.sh
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B audit.py > audit.json
"$py" -I -O -B audit.py > audit_optimized.json
"$py" -I -B -W error audit.py > audit_warnings.json
cmp audit.json audit_optimized.json
cmp audit.json audit_warnings.json
sha256sum audit*.json
