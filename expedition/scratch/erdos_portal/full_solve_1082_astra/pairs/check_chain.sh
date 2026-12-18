#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
export LEAN_PATH="$PWD"
timeout -k 5 20 lean --version
timeout -k 5 45 lean -o ChainRanks.olean ChainRanks.lean
timeout -k 5 240 leanchecker --fresh --verbose ChainRanks
echo "leanchecker --fresh RC=0"
