#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LC_ALL=C
cd deliverable
rm -rf .lake
find . -type d -name __pycache__ -prune -exec rm -rf {} +
find . -type f \( -name '*.pyc' -o -name '*.o' -o -name '*.html' \) -delete
find . -type f ! -name SHA256SUMS -printf '%P\0' | sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS
bash verify.sh
sha256sum -c SHA256SUMS
