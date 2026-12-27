#!/bin/sh
# Check DivertorStability.lean and replay it in the kernel. Give a Lake project whose Mathlib is already built.
set -eu
lib=$(cd "${1:?give the path of a Lake project with a built Mathlib in .lake/packages}" && pwd)
cd "$(dirname "$0")"
name=DivertorStability
ELAN_TOOLCHAIN=$(cat "$lib/.lake/packages/mathlib/lean-toolchain")
export ELAN_TOOLCHAIN CUDA_VISIBLE_DEVICES='' LEAN_NUM_THREADS=2
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
LEAN_PATH="$build"
for pkg in "$lib"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$pkg"; done
export LEAN_PATH
if grep -Enw 'sorry|admit|axiom|unsafe|native_decide' $name.lean; then echo "forbidden word"; exit 1; fi
lean --version
echo "\$ lean -DwarningAsError=true -o $name.olean $name.lean"
lean -DwarningAsError=true -o "$build/$name.olean" $name.lean > "$build/out" 2>&1 || { cat "$build/out"; exit 1; }
cat "$build/out"
for t in $(sed -n 's/^theorem \([A-Za-z0-9_]*\).*/\1/p' $name.lean); do
    grep -Eq "^'$t' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$build/out" || { echo "axiom check failed: $t"; exit 1; }
done
echo "\$ leanchecker --fresh -v $name"
"${LEANCHECKER:-$HOME/.local/bin/leanchecker}" --fresh -v $name
echo "$(grep -c '^theorem ' $name.lean) theorems checked, kernel replay passed, exit code 0"
