#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
set -C
python3 -I -B -c 'import sys; sys.path.insert(0,"."); import replay; print(replay.manifest(),end="")' > SHA256SUMS
