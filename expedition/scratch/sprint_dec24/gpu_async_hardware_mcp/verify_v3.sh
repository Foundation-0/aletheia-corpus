#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
py="$HOME/.venvs/aletheia-gpu/bin/python3"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
check_mode() {
    local name="$1"
    shift
    "$py" "$@" gpu_hardware_mcp_v3.py --cpu-replay >"$tmp/$name" 2>"$tmp/$name.err" || {
        cat "$tmp/$name.err" >&2
        exit 1
    }
    if test -s "$tmp/$name.err"; then
        cat "$tmp/$name.err" >&2
        exit 1
    fi
    cmp "$tmp/base" "$tmp/$name"
}
check_mode base -I -B
check_mode optimized -I -O -B
check_mode warnings -I -B -W error
cp "$tmp/base" r4_v3.json
sha256sum replay_v3.json r4_v3.json
