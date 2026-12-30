#!/usr/bin/env bash
# Run from anywhere. Only the local toolchain and Python standard library are needed.
set -euo pipefail
export CUDA_VISIBLE_DEVICES=""
export PATH="[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.37.1/bin:[REDACTED_SECRET:unix_home_path]/.local/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
cd "$(dirname "$0")/.."
mkdir -p receipts
sha256sum -c receipts/lean.sha256
cd lean_project
lean --version
lake --version
lake build 2>&1 | tee ../receipts/build.log
echo 0 > ../receipts/build.exit
lake env lean Audit.lean > ../receipts/axioms.log 2>&1
echo 0 > ../receipts/axioms.exit
python3 ../scripts/axioms.py ../receipts/axioms.log
python3 ../scripts/replay.py
python3 ../scripts/gates.py | tee ../receipts/verification.txt
