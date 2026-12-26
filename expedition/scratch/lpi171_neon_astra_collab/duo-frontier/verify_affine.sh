#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
OUT=$(mktemp -d "$PWD/.affine.XXXXXXXX")
trap 'rm -rf -- "$OUT"' EXIT
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/lean" --version
for mod in AffineRefinement AffineExpansion ShiftedProducts IteratedShiftedProducts PolynomialExpansion; do
  "$LEAN_SYSROOT/bin/lean" -o "$OUT/$mod.olean" "$mod.lean"
  "$LEAN_SYSROOT/bin/leanchecker" -v "$mod"
done
