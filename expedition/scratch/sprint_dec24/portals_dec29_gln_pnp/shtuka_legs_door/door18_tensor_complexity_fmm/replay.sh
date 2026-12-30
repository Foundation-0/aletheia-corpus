#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum --check SHA256SUMS
v=verify_door18_tensor_fmm.py
python3 -I -B "$v" | cmp - r4-default.txt
python3 -I -O -B "$v" | cmp - r4-optimized.txt
python3 -I -B -W error "$v" | cmp - r4-warnings.txt
cmp r4-default.txt r4-optimized.txt
cmp r4-default.txt r4-warnings.txt
echo 'R4 PASS 3/3'
