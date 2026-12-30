#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" LC_ALL=C.UTF-8 TMPDIR="$PWD"
mkdir -p evidence
name=$1
shift
for mode in plain optimized warnings; do
    case "$mode" in
        plain) flags=(-I -B) ;;
        optimized) flags=(-I -O -B) ;;
        warnings) flags=(-I -B -W error) ;;
    esac
    python3 "${flags[@]}" "$@" > "evidence/$name.$mode.json" 2> "evidence/$name.$mode.stderr"
    test ! -s "evidence/$name.$mode.stderr"
    cmp "evidence/$name.plain.json" "evidence/$name.$mode.json"
done
sha256sum evidence/"$name".*.json
