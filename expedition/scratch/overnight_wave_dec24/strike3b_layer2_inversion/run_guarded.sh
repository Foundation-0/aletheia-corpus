#!/usr/bin/env bash
set -eu
time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 720 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$@"
