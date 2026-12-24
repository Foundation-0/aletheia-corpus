#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES=""
py="$HOME/.venvs/aletheia-gpu/bin/python3"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
sha256sum -c gpu_live_trace_v2.sha256
check_mode() {
    local name="$1"
    shift
    "$py" "$@" verify_gpu_async_mcp_v2_offline.py >"$tmp/$name" 2>"$tmp/$name.err" || {
        cat "$tmp/$name.err" >&2
        exit 1
    }
    test ! -s "$tmp/$name.err"
    cmp "$tmp/base" "$tmp/$name"
}
check_mode base -I -B
check_mode optimized -I -O -B
check_mode warnings -I -B -W error
cp "$tmp/base" replay_v2.json
sha256sum replay_v2.json
