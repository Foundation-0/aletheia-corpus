#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
timeout -k 5 1170 bash parity.sh
timeout -k 5 90 python3 -I -B -W error controls.py
timeout -k 5 90 python3 -I -B -W error early_lean.py
timeout -k 5 30 python3 -I -B -W error bridge_inputs.py
timeout -k 5 1910 bash lean.sh
if grep -nE '\b(sorry|admit|axiom|native_decide)\b' ./*.lean; then exit 1; fi
if test -n "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print -quit)"; then exit 1; fi
echo "PYCACHE=0"
