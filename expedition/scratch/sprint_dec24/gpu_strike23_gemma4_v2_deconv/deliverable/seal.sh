#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c results/freeze.sha256
test -s results/decision.json
if find . -type f ! -name '*.md' ! -name '*.sh' ! -name '*.py' ! -name '*.json' ! -name '*.sha256' ! -name SHA256SUMS | grep -q .; then
    echo 'Unexpected file type' >&2
    exit 1
fi
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs -d '\n' sha256sum > SHA256SUMS
sha256sum --quiet -c SHA256SUMS
sha256sum SHA256SUMS
