#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/github_engine_pkg"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
for mode in default optimized strict; do
    flags=(-I -B)
    case "$mode" in
        optimized) flags=(-I -O -B) ;;
        strict) flags=(-I -B -W error) ;;
    esac
    echo "${flags[*]}"
    "$HOME/.venvs/aletheia-gpu/bin/python3" "${flags[@]}" test_cpu.py -v
done
