#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 CUDA_VISIBLE_DEVICES="" TRITON_INTERPRET=1 TOKENIZERS_PARALLELISM=false
py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
if test -f SHA256SUMS; then sha256sum --check --quiet SHA256SUMS; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$py" -I -B verify.py > "$tmp/cpu.json"
"$py" -I -O -B verify.py > "$tmp/optimized.json"
"$py" -I -B -W error verify.py > "$tmp/warnings.json"
cmp "$tmp/cpu.json" "$tmp/optimized.json"
cmp "$tmp/cpu.json" "$tmp/warnings.json"
if test -f SHA256SUMS; then cmp cpu.json "$tmp/cpu.json"; fi
cp "$tmp"/*.json .
sha256sum cpu.json optimized.json warnings.json
