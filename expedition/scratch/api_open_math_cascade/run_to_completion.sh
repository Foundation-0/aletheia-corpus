#!/usr/bin/env bash
set -euo pipefail
DIR="$HOME/Projects/expedition/scratch/api_open_math_cascade"
export PYTHONPATH="$DIR"
export PYTHONDONTWRITEBYTECODE=1
PY="python3 -I -B $DIR/open_math_cascade.py --max-usd 15.00"
$PY --max-minutes 35 stage1-collect
$PY stage2
$PY stage3-submit
$PY --max-minutes 35 stage3-collect
$PY report
