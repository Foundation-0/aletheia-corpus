#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
python3 -I -B oracle.py >build/r4-1.log
python3 -I -O -B oracle.py >build/r4-2.log
python3 -I -B -W error oracle.py >build/r4-3.log
cmp build/r4-{1,2}.log
cmp build/r4-{1,3}.log
sha256sum build/r4-{1,2,3}.log
cat build/r4-1.log
