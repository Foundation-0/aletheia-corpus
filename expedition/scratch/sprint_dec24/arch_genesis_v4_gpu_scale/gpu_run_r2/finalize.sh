#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES='' WEIGHTS=0
test "$(find . -maxdepth 1 -name '*.eval.post.json' | wc -l)" -eq 16
if [[ ! -f SHA256SUMS ]]; then bash seal.sh; fi
bash parity.sh
test "$(wc -l < ../FINDINGS_CDQI_1M_R2.md)" -le 35
{ find . -maxdepth 1 -type f ! -name SHA256SUMS_R2 -printf '%f\n'; echo ../FINDINGS_CDQI_1M_R2.md; } |
  LC_ALL=C sort | while IFS= read -r file; do sha256sum "$file"; done > SHA256SUMS_R2
sha256sum -c SHA256SUMS_R2
