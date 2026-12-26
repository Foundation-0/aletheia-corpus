#!/bin/bash
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
packages="${PACKAGES:-[REDACTED_SECRET:unix_home_path]/Projects/expedition/worktrees/upstream_lean-stochastic-thermodynamics/.lake/packages}"
export LEAN_PATH="$(printf '%s:' "$packages"/*/.lake/build/lib/lean)"
exec lean +leanprover/lean4:v4.36.0 "$here/${1:-Half.lean}"
