#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
timeout -k 5 90 lake build
echo "lake build RC=0"
timeout -k 5 240 lake env leanchecker --fresh Astra151
echo "leanchecker --fresh Astra151 RC=0"
