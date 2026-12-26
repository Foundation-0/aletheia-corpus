#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
test ! -e results.json
python3 -I -B build.py
sha256sum build.py port.py gpu.py run.sh ../monitor.py ../fit.safetensors ../results.json > inputs.sha256
budget=$(python3 -I -B -c 'import json; print(int(838-json.load(open("../telemetry.json"))["total_seconds"]))')
test "$budget" -gt 0
exec python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- timeout --kill-after=1 "$budget" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ../monitor.py
