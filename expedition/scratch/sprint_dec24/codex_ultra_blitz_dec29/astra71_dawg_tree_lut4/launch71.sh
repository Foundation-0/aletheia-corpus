#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export STAGE71="${1:-initial}"
case "$STAGE71" in
  initial) entry=src/live71.py ;;
  optimized) entry=src/post71.py ;;
  profile|profile_opt)
    entry=src/profile71.py
    export INITIAL71="${INITIAL71:?set to the complete baseline run directory}"
    ;;
  *) exit 2 ;;
esac
P="$HOME/.venvs/aletheia-gpu/bin/python"
mkdir -p gpu_runs
log="gpu_runs/${STAGE71}-$(date +%s).log"
echo "$log"
{
  date --iso-8601=seconds
  nvidia-smi
  "$P" -I -B "$entry" --gpu
} 2>&1 | tee "$log"
