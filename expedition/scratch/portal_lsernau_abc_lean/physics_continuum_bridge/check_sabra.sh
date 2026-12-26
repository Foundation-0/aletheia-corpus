#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$here"/../astra_unlocks/STRIKES_LPI152/{AbcSharp70,Erdos977OrderClass}.lean "$here"/SabraPrime.lean "$build/"
# Keep the generic order lemmas, avoiding the conflicting second copy of WittVanishing.
sed -e "s/^import Theorems.Abc$/import AbcSharp70/" -e "/Specializations to the compiled rational abc theorem/,$ d" "$build/Erdos977OrderClass.lean" > "$build/OrderPrefix.lean"
printf "\nend\nend Erdos977\n" >> "$build/OrderPrefix.lean"
cd "$here/../repo"
flock /tmp/aletheia_lean_abc.lock lake env bash -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for mod in AbcSharp70 OrderPrefix SabraPrime; do
    lean --root="$1" -o "$1/$mod.olean" "$1/$mod.lean"
  done
' bash "$build"
