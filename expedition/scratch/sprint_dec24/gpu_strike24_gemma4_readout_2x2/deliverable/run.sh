#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
python_cpu() { "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$@"; }
sha256sum --quiet -c freeze.sha256
python_cpu heldout.py
bash guard.sh reference_job
bash guard.sh evaluate FRESH
cp results/evaluate.gpu_mib results/evaluate_FRESH.gpu_mib
bash guard.sh evaluate DIAGNOSTIC_OLD_TEST
mv results/evaluate.gpu_mib results/evaluate_DIAGNOSTIC_OLD_TEST.gpu_mib
bash guard.sh cold
python_cpu audit.py
