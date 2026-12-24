#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
ulimit -v 480000
python="$HOME/.venvs/aletheia-gpu/bin/python3"
for mode in normal optimized warnings
do
    options=()
    case "$mode" in
        optimized) options=(-O) ;;
        warnings) options=(-W error) ;;
    esac
    "$python" -I -B "${options[@]}" verify_pilot2_survivors.py > "verify_$mode.log"
    grep '^PASS ' "verify_$mode.log"
    sha256sum PILOT2_SURVIVORS_CERT.json >> "verify_$mode.log"
    cmp verify_normal.log "verify_$mode.log"
done
