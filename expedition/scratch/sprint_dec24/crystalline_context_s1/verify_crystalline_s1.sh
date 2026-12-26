#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c replay_crystalline_s1.sha256
for mode in A B C; do
    case "$mode" in
        A) args=(-I -B) ;;
        B) args=(-I -O -B) ;;
        C) args=(-I -B -W error) ;;
    esac
    "$PY" "${args[@]}" verify_crystalline_s1.py > "abort_r4_$mode.out" 2> "abort_r4_$mode.err" || { cat "abort_r4_$mode.err" >&2; exit 1; }
    test ! -s "abort_r4_$mode.err"
    cmp abort_r4_A.out "abort_r4_$mode.out"
done
cat abort_r4_A.out
sha256sum abort_r4_?.out
