#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES='' LEAN_NUM_THREADS=1
logs=$(realpath "$1")
build=$(realpath .lake/build/lib/lean)
modules=(SpinorWY.CompactWY SpinorWY.Factor SpinorWY.Flow SpinorWY.GeneralField SpinorWY.Hopf SpinorWY.PolarMap SpinorWY.Rotation SpinorWY.Schemes SpinorWY VerifyAxioms)
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/VerifyAxioms.olean VerifyAxioms.lean > "$logs/axiom_audit.log" 2>&1
tail -11 "$logs/axiom_audit.log"
if rg -in '(^|: )(warning|error):' "$logs/axiom_audit.log"; then exit 1; fi

# The checker selects a prefix. Keep leaf imports resolvable by name while
# putting their real paths outside the search roots during umbrella enumeration.
shadow=$(mktemp -d "$logs/umbrella.XXXXXX")
trap 'rm -rf -- "$shadow"' EXIT
cp "$build/SpinorWY.olean" "$shadow/"
ln -s "$build/SpinorWY" "$shadow/SpinorWY"
lean_path=$(lake env printenv LEAN_PATH)
IFS=: read -r -a entries <<< "$lean_path"
found=0
for i in "${!entries[@]}"; do
    if [[ ${entries[i]} == "$build" ]]; then
        entries[i]=$shadow
        found=$((found + 1))
    fi
done
test "$found" -eq 1
shadow_path=$(IFS=:; printf '%s' "${entries[*]}")
: > "$logs/replays.tsv"
for module in "${modules[@]}"; do
    if [[ $module == SpinorWY ]]; then
        lake env env LEAN_PATH="$shadow_path" leanchecker -v "$module" > "$logs/replay-$module.log" 2>&1
    else
        lake env leanchecker -v "$module" > "$logs/replay-$module.log" 2>&1
    fi
    cmp <(printf 'replaying %s\n' "$module") "$logs/replay-$module.log"
    printf '%s\t0\n' "$module" | tee -a "$logs/replays.tsv"
done
