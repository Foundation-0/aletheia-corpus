#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
packages=${PACKAGES:-[REDACTED_SECRET:unix_home_path]/Projects/expedition/worktrees/upstream_lean-stochastic-thermodynamics/.lake/packages}
export LEAN_PATH="$PWD"
for path in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$path"; done
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
timeout -k 5 20 lean --version
timeout -k 5 150 lean -o Projection.olean Projection.lean
timeout -k 5 300 leanchecker --fresh --verbose Projection
echo "leanchecker --fresh RC=0"
