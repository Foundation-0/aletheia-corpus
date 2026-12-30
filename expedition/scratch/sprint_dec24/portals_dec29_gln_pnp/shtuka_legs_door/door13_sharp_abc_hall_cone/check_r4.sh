#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C TMPDIR="$PWD"
file=verify_door13_sharp_abc_hall_cone.py
{
  python3 --version
  python3 -I -B "$file" > r4-default.txt
  python3 -I -O -B "$file" > r4-optimized.txt
  python3 -I -B -W error "$file" > r4-warnings.txt
  cmp r4-default.txt r4-optimized.txt
  cmp r4-default.txt r4-warnings.txt
  grep -Fx 'PASS exact rational and integer checks' r4-default.txt
  wc -c r4-{default,optimized,warnings}.txt
  sha256sum r4-{default,optimized,warnings}.txt
  echo 'R4 3/3 byte-identical RC=0'
} | tee R4_RECEIPT.txt
