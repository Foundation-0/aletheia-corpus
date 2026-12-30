#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -I -B lock48.py lock
python3 -I -B lock48.py open
for model in smol qwen base instruct; do
    ./guard.sh "test_$model"
done
./guard.sh live_winner
./guard.sh serve_winner
./guard.sh full_winner
