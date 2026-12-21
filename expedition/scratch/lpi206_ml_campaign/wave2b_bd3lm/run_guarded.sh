#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 MKL_NUM_THREADS=4 TORCH_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 TOKENIZERS_PARALLELISM=false
py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
guard=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py
if [[ ! -f "$guard" ]]; then guard=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py; fi
exec "$py" -I -B "$guard" --exec --min-mem-gib 12 --timeout-seconds 900 -- taskset -c 0-3 "$py" -I -B "$@"
