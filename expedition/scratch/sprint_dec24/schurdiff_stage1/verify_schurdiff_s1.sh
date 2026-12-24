#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES='' HF_HUB_OFFLINE=1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
run_mode() {
    local name=$1
    shift
    python3 "$@" audit.py >"$tmp/$name" 2>"$tmp/$name.err" || { cat "$tmp/$name.err" >&2; exit 1; }
    if test -s "$tmp/$name.err"; then cat "$tmp/$name.err" >&2; exit 1; fi
}
run_mode normal -I -B
run_mode optimized -I -O -B
run_mode strict -I -B -W error
cmp "$tmp/normal" "$tmp/optimized"
cmp "$tmp/normal" "$tmp/strict"
cat "$tmp/normal"
printf '3/3 byte-identical, empty stderr, stdout SHA256 '
sha256sum "$tmp/normal" | cut -d' ' -f1
