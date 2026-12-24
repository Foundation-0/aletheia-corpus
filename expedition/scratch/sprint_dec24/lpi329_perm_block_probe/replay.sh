#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
PY=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
sha256sum -c results.sha256
for mode in A B C; do
    case "$mode" in
        A) args=(-I -B) ;;
        B) args=(-I -O -B) ;;
        C) args=(-I -B -W error) ;;
    esac
    "$PY" "${args[@]}" verify_perm_blocks.py >"r4_$mode.out" 2>"r4_$mode.err" || { cat "r4_$mode.err" >&2; exit 1; }
    test ! -s "r4_$mode.err"
    cmp r4_A.out "r4_$mode.out"
done
cat r4_A.out
sha256sum r4_?.out
