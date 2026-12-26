#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
file="$PWD"/Reduction.lean
cd "${MATHLIB_PROJECT:-../../../../worktrees/upstream_lean-stochastic-thermodynamics}"
lake env lean "$file"
