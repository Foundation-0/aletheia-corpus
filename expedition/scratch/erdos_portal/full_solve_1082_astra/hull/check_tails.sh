#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
timeout -k 5 15 lean --version
timeout -k 5 150 lean -o TailCheck.olean TailCheck.lean
timeout -k 5 180 leanchecker --fresh --verbose TailCheck
echo "leanchecker --fresh RC=0"
