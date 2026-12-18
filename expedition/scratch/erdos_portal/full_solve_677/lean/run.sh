#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
cache=${MATHLIB_PACKAGES:-[REDACTED_SECRET:unix_home_path]/Projects/expedition/worktrees/upstream_lean-stochastic-thermodynamics/.lake/packages}
export LEAN_PATH=""
for lib in "$cache"/*/.lake/build/lib/lean; do LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$lib"; done
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Separation.lean
