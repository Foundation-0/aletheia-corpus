#!/usr/bin/env bash
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
mkdir -p evidence
date -u +%FT%TZ > evidence/github.time
for pair in 'commits commits?per_page=10' 'head commits/9924a353b78b2920c20fdf585ae0e302d6206451' 'branches branches' 'issues issues?state=all&per_page=100' 'pulls pulls?state=all&per_page=100' 'comments issues/comments?since=2026-12-29T06:34:00Z' 'abc contents/AbcConjecture' 'zp contents/ZilberPink' 'results contents/Results'; do
  read -r dest endpoint <<< "$pair"
  gh api "repos/constantterm/gln/$endpoint" > "evidence/$dest.json"
done
date -u +%FT%TZ >> evidence/github.time
date -u +%FT%TZ > evidence/mit.time
curl --max-time 20 --retry 2 -fsSL -D evidence/mit.headers https://math.mit.edu/~drew/gln/ -o evidence/mit.html
curl --max-time 20 --retry 2 -fsSL -D evidence/patch.headers https://math.mit.edu/~drew/gln/record/build-gln3/final/patch/patch.diff -o evidence/patch.diff
date -u +%FT%TZ >> evidence/mit.time
