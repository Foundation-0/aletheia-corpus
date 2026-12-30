#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B lock52.py lock
python3 -I -B lock52.py open
for item in test_instruct test_base live_winner serve_winner; do
    ./guard.sh "$item"
done
