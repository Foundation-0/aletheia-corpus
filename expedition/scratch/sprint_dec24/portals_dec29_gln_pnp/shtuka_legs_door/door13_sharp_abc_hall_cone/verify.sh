#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export TMPDIR="$PWD"
bash check_lean.sh
bash check_r4.sh
if [[ ${1-} = --full ]]; then
  bash integration/run.sh
fi
sha256sum -c SHA256SUMS
