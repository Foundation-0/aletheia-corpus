#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD" CUDA_CACHE_DISABLE=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- ./benchmark 2>&1 | tee run.log
mib=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits)
echo "EXIT_VRAM_MIB=$mib" | tee exit_vram.txt
(( mib < 50 ))
"$py" -I -B diagnose.py analyze | tee analysis.txt
