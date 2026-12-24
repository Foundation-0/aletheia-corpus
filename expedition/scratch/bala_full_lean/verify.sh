#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
flock /tmp/lean_build.lock lake build > build.log 2>&1
echo "lake build RC=0"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
flock /tmp/lean_build.lock "$HOME/.local/bin/leanchecker" --fresh Bala > checker.log 2>&1
echo "leanchecker --fresh Bala RC=0" | tee -a checker.log
python3 audit.py
