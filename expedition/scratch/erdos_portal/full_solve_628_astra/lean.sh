#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"
work=$(mktemp -d ./kernel.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$PWD/$work"
timeout -k 5 30 lean --version
timeout -k 5 60 lean -DwarningAsError=true -o "$work/Transfer.olean" Transfer.lean
timeout -k 5 180 leanchecker --fresh --verbose Transfer
echo 'leanchecker --fresh RC=0'
