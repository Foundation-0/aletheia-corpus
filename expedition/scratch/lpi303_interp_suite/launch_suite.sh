#!/usr/bin/env bash
set -euo pipefail

# LPI-303 Interp-Suite v2 Live Server Launcher
# Runs purely headless on http://127.0.0.1:8766 (NEVER opens a browser).
# Usage: ./launch_suite.sh [--port 8766] [--preload smollm2-360m] [--device auto|cuda|cpu]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PYTHON_BIN="${HOME}/.venvs/aletheia-gpu/bin/python3"

if [[ ! -x "${PYTHON_BIN}" ]]; then
  echo "ERROR: expected venv python at ${PYTHON_BIN}" >&2
  exit 1
fi

export HF_HUB_OFFLINE=1
export TRANSFORMERS_OFFLINE=1
export PYTORCH_CUDA_ALLOC_CONF="expandable_segments:True"
export PYTHONDONTWRITEBYTECODE=1

exec "${PYTHON_BIN}" -I -B "${SCRIPT_DIR}/live_interp_server.py" \
  --host 127.0.0.1 \
  "$@"
