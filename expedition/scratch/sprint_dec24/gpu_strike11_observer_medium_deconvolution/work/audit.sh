#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
work=$PWD
cd ../deliverable
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict
(cd "$work" && python3 -I -B compile.py)
find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS
./reproduce_cpu.sh > "$work/verified.txt"
sha256sum SHA256SUMS results/summary.json "$work/verified.txt"
cd "$work"
python3 -I -B -W error check.py
test ! -e /tmp/g11_scratch
nvidia-smi --query-gpu=name,memory.used,utilization.gpu --format=csv,noheader | tee exit.txt
