#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
mkdir -p receipts
for stem in "$@"; do
  for mode in plain opt strict; do
    flags=(-I -B)
    if [[ $mode == opt ]]; then flags=(-I -O -B); fi
    if [[ $mode == strict ]]; then flags=(-I -B -W error); fi
    base=receipts/$stem.$mode
    "$python" "${flags[@]}" "$stem.py" >"$base.out" 2>"$base.err" || { cat "$base.err"; exit 1; }
    test ! -s "$base.err"
    sha256sum "$stem.json" > "$base.hash"
    cmp "receipts/$stem.plain.hash" "$base.hash"
    cmp "receipts/$stem.plain.out" "$base.out"
    sha256sum "$base.out" "$stem.json"
  done
done
test -z "$(find . -name __pycache__ -print -quit)"
