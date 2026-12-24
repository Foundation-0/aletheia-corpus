#!/usr/bin/env bash
set -euo pipefail
WT="$HOME/Projects/atlas-wt-59229"
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
OUT="/tmp/atlas_59229_r3_verify"
rm -rf "$OUT" && mkdir -p "$OUT/MathlibExt/NumberTheory"
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"

OPTS=(
  -Dpp.unicode.fun=true
  -DautoImplicit=false
  -DrelaxedAutoImplicit=false
  -Dweak.linter.mathlibStandardSet=true
  -DmaxSynthPendingDepth=3
  -Dweak.linter.style.longLine=true
  -Dweak.linter.style.multiGoal=true
  -Dweak.linter.style.emptyLine=true
  -Dweak.linter.style.header=true
  -Dweak.linter.unusedVariables=true
)

echo "=== MAX LINE LEN ==="
awk '{ if (length($0) > 100) printf "%d (%d): %s\n", NR, length($0), $0 }' "$WT/library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean" || true

echo "=== LEAN COMPILE ==="
for mod in KFull AbcConjecture ErdosPowerfulFromAbc; do
  "$LEAN_SYSROOT/bin/lean" "${OPTS[@]}" -R "$WT/library" -o "$OUT/MathlibExt/NumberTheory/$mod.olean" "$WT/library/MathlibExt/NumberTheory/$mod.lean"
  echo "COMPILED $mod OK"
done

echo "=== LEANCHECKER ==="
"$LEAN_SYSROOT/bin/leanchecker" -v MathlibExt.NumberTheory.AbcConjecture
"$LEAN_SYSROOT/bin/leanchecker" -v MathlibExt.NumberTheory.ErdosPowerfulFromAbc

echo "=== BRIDGE SHA256 ==="
sha256sum "$WT/library/MathlibExt/NumberTheory/AbcConjecture.lean"

echo "=== REPO CHECKS ==="
(cd "$WT" && python3 checks/check_copyright.py --all | tail -n 3)
(cd "$WT" && python3 checks/import_policy.py | tail -n 3)
(cd "$WT" && python3 checks/check_quoted_passages.py | tail -n 3)
(cd "$WT" && git diff --check)

rm -rf "$OUT"
echo "ALL_PRECOMMIT_CHECKS_PASSED"
