#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
sha256sum -c --strict --quiet SHA256SUMS
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort > "$tmp/tree"
cut -c67- SHA256SUMS | cmp - "$tmp/tree"
python3 -I -B src/replay.py > "$tmp/plain" 2>"$tmp/a"
python3 -I -O -B src/replay.py > "$tmp/opt" 2>"$tmp/b"
python3 -I -B -W error src/replay.py > "$tmp/warn" 2>"$tmp/c"
for err in "$tmp/a" "$tmp/b" "$tmp/c"; do test ! -s "$err"; done
cmp "$tmp/plain" "$tmp/opt"
cmp "$tmp/plain" "$tmp/warn"
cat "$tmp/plain"
