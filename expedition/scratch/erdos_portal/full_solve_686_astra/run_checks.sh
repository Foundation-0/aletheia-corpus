#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p validation
for mode in base optimized warnings; do
  case "$mode" in
    base) opts=(-I -B);;
    optimized) opts=(-I -O -B);;
    warnings) opts=(-I -B -W error);;
  esac
  for job in a b; do
    log="validation/${job}_${mode}.log"
    timeout -k 5 150 python3 "${opts[@]}" "oracle_${job}.py" >"$log"
    cmp "validation/${job}_base.log" "$log"
    echo "oracle $job $mode rc=0"
  done
done
sha256sum oracle_?.py validation/[ab]_*.log
if find . -name __pycache__ -o -name '*.pyc' | grep .; then exit 1; fi
