#!/usr/bin/env bash
set -euo pipefail
H="$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4"
cd "$(dirname "$0")"
bash guard.sh bash -c '"$PYTHON" -I -B "$1/verify_gpu.py" --samples "$2/samples.json" > "$2/smoke.json"' _ "$H" "$PWD/evidence" > evidence/smoke.log 2>&1
cat evidence/smoke.log
