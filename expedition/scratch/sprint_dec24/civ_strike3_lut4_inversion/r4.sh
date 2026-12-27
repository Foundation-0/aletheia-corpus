#!/usr/bin/env bash
set -euo pipefail
for mode in base opt warn; do
    MODE=$mode bash guard.sh parity.py > "parity-$mode.json"
    cmp parity-base.json "parity-$mode.json"
done
sha256sum parity-*.json
