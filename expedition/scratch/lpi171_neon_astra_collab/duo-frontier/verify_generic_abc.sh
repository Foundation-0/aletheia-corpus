#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
OUT=$(mktemp -d "$PWD/.generic_abc.XXXXXXXX")
trap 'rm -rf -- "$OUT"' EXIT
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/lean" --version
printf 'Arithmetic revision %s\n' "$(git -C "$BASE" rev-parse HEAD)"
for mod in GenericHyperplaneJacobian GenericManyTermAbc; do
  echo "Checking $mod.lean"
  if grep -nE '\b(sorry|admit|axiom)\b' "$mod.lean"; then
    echo "Unexpected placeholder or axiom declaration" >&2
    exit 1
  fi
  "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o "$OUT/$mod.olean" "$mod.lean" | tee "$OUT/$mod.log"
  while read -r name; do
    grep -Eq "^'GenericAbc[.]${name}' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$" "$OUT/$mod.log" || {
      echo "Missing or unexpected axiom report for $name" >&2
      exit 1
    }
  done < <(awk '$1 == "theorem" { print $2 }' "$mod.lean")
  "$LEAN_SYSROOT/bin/leanchecker" -v "$mod"
  echo "$mod PASS"
done
echo 'SHA-256'
sha256sum GenericHyperplaneJacobian.lean GenericManyTermAbc.lean verify_generic_abc.sh
