#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
lib=${1:-$(realpath ../../../portal_lsernau_abc_lean/fc_wt_fermat_catalan/.lake/packages)}
test "$(git -C "$lib/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
export LEAN_PATH=.
for package in "$lib"/*; do export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"; done
lean +v4.34.1 -DautoImplicit=false Transfer.lean
