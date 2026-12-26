#!/usr/bin/env bash
# Rebuild SHA256SUMS over every file here except itself, then verify it.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
rm -rf __pycache__
find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum --check --quiet SHA256SUMS && echo "SHA256SUMS: $(wc -l < SHA256SUMS) files verified"
