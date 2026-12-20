#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
OUT=$(mktemp -d /tmp/lpi171_duo-symbol_olean.XXXXXXXX)
trap 'rm -rf -- "$OUT"' EXIT
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/lean" --version
for m in "$@"; do
  if [[ $m = DazeCounting ]]; then
    DAZE="$PWD/../../lpi163_daze_full_paper"
    "$LEAN_SYSROOT/bin/lean" -R "$DAZE" -o "$OUT/$m.olean" "$DAZE/$m.lean"
    "$LEAN_SYSROOT/bin/leanchecker" -v "$m"
    continue
  fi
  "$LEAN_SYSROOT/bin/lean" -o "$OUT/$m.olean" "$m.lean"
  "$LEAN_SYSROOT/bin/leanchecker" -v "$m"
done
