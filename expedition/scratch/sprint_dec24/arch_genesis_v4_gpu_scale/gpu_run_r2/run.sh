#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash guard.sh "$@"
bash guard.sh post.py "$2"
