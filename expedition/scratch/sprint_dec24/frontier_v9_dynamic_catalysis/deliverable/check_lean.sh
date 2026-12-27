#!/bin/sh
# Requires an installed toolchain and a prebuilt Mathlib on LEAN_PATH.
set -eu
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
src=$(cd "$(dirname "$0")" && pwd)
: "${LEAN_PATH:?Set LEAN_PATH to the absolute library paths of a built Mathlib environment}"
here=$(mktemp -d)
trap 'rm -rf "$here"' EXIT
cp "$src/DynamicCatalysis.lean" "$here"
cd "$here"
export LEAN_PATH="$here:$LEAN_PATH"
if grep -Eq '\b(sorry|admit|axiom|unsafe|native_decide)\b' DynamicCatalysis.lean; then exit 1; fi
if ! lean -j2 -DwarningAsError=true -o DynamicCatalysis.olean DynamicCatalysis.lean >log 2>&1; then
    cat log
    exit 1
fi
cat log
count=0
for name in $(sed -n 's/^theorem \([a-z_]*\) .*/\1/p' DynamicCatalysis.lean); do
    grep -Eq "^'DynamicCatalysis\.$name' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" log
    count=$((count+1))
done
test "$count" -gt 0
test "$count" -eq "$(grep -c '^theorem ' DynamicCatalysis.lean)"
checker=${LEAN_CHECKER:-"$HOME/.local/bin/leanchecker"}
if [ ! -x "$checker" ]; then checker=leanchecker; fi
"$checker" --fresh -v DynamicCatalysis
printf 'Fresh replay passed for %s theorems (RC=0)\n' "$count"
