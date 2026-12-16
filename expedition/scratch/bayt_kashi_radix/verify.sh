#!/bin/bash
export S="$(cd "$(dirname "$0")" && pwd)"
export D="$S/study" TMPDIR="$S" CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
export PY312="$HOME/.local/share/uv/python/cpython-3.12-linux-x86_64-gnu/bin/python3"
set -eu
cd "$D"
ulimit -v 98304
python3 -I -B verify_radix.py --standalone > "$S/m1"
python3 -I -O -B verify_radix.py --standalone > "$S/m2"
python3 -I -B -W error verify_radix.py --standalone > "$S/m3"
python3 -I -O -B -W error verify_radix.py --standalone > "$S/m4"
for file in "$S"/m[1234]; do cmp "$file" certificate.json; done
sha256sum "$S"/m[1234] certificate.json
python3 -I -O -B -W error test_radix.py
sh check.sh
PATH="$(dirname "$PY312"):$PATH" sh check.sh
"$HOME/.local/bin/aletheia" audit-check . --scripts verify_radix.py --safety-scan --json > "$S/audit-final.json"
head -24 "$S/audit-final.json"
