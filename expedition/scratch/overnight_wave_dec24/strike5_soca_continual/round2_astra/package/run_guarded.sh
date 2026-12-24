#!/usr/bin/env bash
set -euo pipefail
script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
guard="${HOST_RESOURCE_GUARD:-$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py}"
python_bin="${SOCA_PYTHON:-$HOME/.venvs/aletheia-gpu/bin/python3}"
driver=gpu_bench_soca_continual.py
if [[ ${1:-} == --probe ]]; then
  driver=probe_drift.py
  shift
fi
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
python3 -I -B "$guard" --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- \
  bash -euc '
    "$@"
    used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits -i 0)
    printf "post-run nvidia-smi %s MiB\n" "$used"
    [[ "$used" =~ ^[0-9]+$ && "$used" -lt 50 ]]
  ' guarded "$python_bin" -I -B "$script_dir/$driver" "$@"
