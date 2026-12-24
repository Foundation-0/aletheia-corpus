#!/usr/bin/env bash
# Offline replay. No GPU calls, network access or paid jobs.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
if test -f SHA256SUMS; then sha256sum -c SHA256SUMS; fi
python_bin="${PYTHON:-$HOME/.venvs/aletheia-gpu/bin/python}"
"$python_bin" verify_bayes.py
"$python_bin" verdict.py
if test -f SHA256SUMS; then sha256sum -c SHA256SUMS; fi
