#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p r4
for label in normal optimized warnings; do
    case "$label" in
      normal) flags=(-I -B);;
      optimized) flags=(-I -O -B);;
      warnings) flags=(-I -B -W error);;
    esac
    rc=0
    python3 "${flags[@]}" verify_astra06_braid23.py > "r4/$label.out" 2> "r4/$label.err" || rc=$?
    echo "python3 ${flags[*]} rc=$rc stderr=$(wc -c < "r4/$label.err") stdout=$(sha256sum "r4/$label.out" | cut -d' ' -f1)"
    test "$rc" -eq 0 && test ! -s "r4/$label.err" || { cat "r4/$label.err"; exit 1; }
    cmp r4/normal.out "r4/$label.out"
done
cat r4/normal.out
