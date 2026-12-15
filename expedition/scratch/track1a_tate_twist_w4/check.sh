#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
destination=$1
mkdir -p "$destination"
cp lean-toolchain lakefile.toml TateLift.lean "$destination/"
(
    cd "$destination"
    flock /tmp/lean_build.lock bash -ec '
        lean --version
        lake build
        echo "lake build RC=0"
        lake env "$HOME/.local/bin/leanchecker" --fresh TateLift
        echo "leanchecker --fresh RC=0"
    '
) > lean.log 2>&1
cat lean.log
