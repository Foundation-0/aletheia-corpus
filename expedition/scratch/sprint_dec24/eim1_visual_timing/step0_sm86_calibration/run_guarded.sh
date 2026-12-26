#!/bin/bash
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD" CUDA_CACHE_DISABLE=1
exec "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- ./sm86_calibrator "$@"
