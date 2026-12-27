#!/bin/sh
# Supply an existing Mathlib project whose toolchain is already installed.
set -eu
lib=$(cd "${1:?give the path of the built Mathlib project}" && pwd)
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES='' LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN="$(cat "$lib/lean-toolchain")"
test -d "$HOME/.elan/toolchains/$(printf '%s' "$ELAN_TOOLCHAIN" | sed 's|/|--|g;s|:|---|g')"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
LEAN_PATH="$build"
for pkg in "$lib"/.lake/packages/*/.lake/build/lib/lean; do
    test -d "$pkg"
    LEAN_PATH="$LEAN_PATH:$pkg"
done
export LEAN_PATH
lean --version
lean -j2 -o "$build/FiniteThicknessLimit.olean" FiniteThicknessLimit.lean > "$build/check" 2>&1 || { cat "$build/check"; exit 1; }
cat "$build/check"
if grep -Eq '\b(sorry|admit|axiom|unsafe|native_decide)\b' FiniteThicknessLimit.lean; then exit 1; fi
names=$(sed -n 's/^theorem \([a-z_]*\) .*/\1/p' FiniteThicknessLimit.lean)
for name in $names; do
    grep -Eq "^'$name' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$build/check"
done
"$HOME/.local/bin/leanchecker" --fresh -v FiniteThicknessLimit
printf 'Fresh replay passed for %s theorems. Exit code 0.\n' "$(grep -c '^theorem ' FiniteThicknessLimit.lean)"
