#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_PATH=.
lean --version
for name in EvenRows HingeIff TenExact TenAll TwelveExact; do
  echo "Compiling $name"
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
leanchecker -v EvenRows HingeIff TenExact TenAll TwelveExact
