#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
src=LatticeMetamaterials.lean
test -d .lake/packages/mathlib/.lake/build/lib/lean || { echo "A local Mathlib build is required" >&2; exit 1; }
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build/lib/lean
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lean -j2 -DwarningAsError=true -o .lake/build/lib/lean/LatticeMetamaterials.olean "$src" >"$log" 2>&1 || { cat "$log"; exit 1; }
cat "$log"
if grep -Eq '\b(sorry|admit|axiom|unsafe|native_decide)\b' "$src"; then exit 1; fi
names=$(sed -n 's/^theorem \([a-z_]*\) .*/\1/p' "$src")
test -n "$names"
for name in $names; do
  grep -Eq "^'LatticeMetamaterials\\.$name' (depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]|does not depend on any axioms)$" "$log"
done
checker="${LEAN_CHECKER:-$HOME/.local/bin/leanchecker}"
if [ ! -x "$checker" ]; then checker=leanchecker; fi
"$checker" --fresh -v LatticeMetamaterials
echo "Fresh replay passed for $(grep -c '^theorem ' "$src") theorems"
