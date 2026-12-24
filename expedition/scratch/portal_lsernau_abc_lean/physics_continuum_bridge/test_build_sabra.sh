#!/usr/bin/env bash
set -euo pipefail
LEAN_FILE="${1:?usage: bash test_build.sh <SabraPrime.lean>}"
SCRATCH="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp "$SCRATCH/astra_unlocks/STRIKES_LPI152/AbcSharp70.lean" "$build/"
cp "$SCRATCH/astra_unlocks/STRIKES_LPI152/Erdos977OrderClass.lean" "$build/"
cp "$LEAN_FILE" "$build/SabraPrime.lean"
sed -e "s/^import Theorems.Abc$/import AbcSharp70/" \
    -e "/Specializations to the compiled rational abc theorem/,\$ d" \
    "$build/Erdos977OrderClass.lean" > "$build/OrderPrefix.lean"
printf "\nend\nend Erdos977\n" >> "$build/OrderPrefix.lean"
cd "$SCRATCH/repo"
flock /tmp/aletheia_lean_abc.lock lake env bash -ec '
  export LEAN_PATH="$1:$LEAN_PATH"
  for mod in AbcSharp70 OrderPrefix SabraPrime; do
    echo "=== Compiling $mod ==="
    lean --root="$1" -o "$1/$mod.olean" "$1/$mod.lean" 2>&1
  done
' bash "$build"
echo "BUILD OK"
