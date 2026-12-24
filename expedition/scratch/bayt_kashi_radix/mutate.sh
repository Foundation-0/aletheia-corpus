#!/bin/bash
export S="$(cd "$(dirname "$0")" && pwd)"
export D="$S/study" TMPDIR="$S" CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
export PY312="$HOME/.local/share/uv/python/cpython-3.12-linux-x86_64-gnu/bin/python3"
set -eu
cd "$D"
"$HOME/.local/bin/aletheia" mutate verify_radix.py --work-root . --test-cmd 'python3 test_radix.py' --max-mutants 0 --workers 1 --timeout 10 --json > "$S/mutants.json"
