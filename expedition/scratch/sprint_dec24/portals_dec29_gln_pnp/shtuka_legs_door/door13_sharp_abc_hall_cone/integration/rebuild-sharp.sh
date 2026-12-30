#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
cd "$build"
mkdir -p AbcImproved
for f in Range Defs GluedSystem Pullback Vanishing OnLine Count Slope Rational Comparison Tuned PlainCount; do
  path="studies/abc-improved/lean/AbcImproved/$f.lean"
  git -C "$M" show "7aa2c2c7e9409d3692c542c247c698df58fa771f:$path" > "AbcImproved/$f.lean"
  cmp "AbcImproved/$f.lean" "$D7/AbcImproved/$f.lean"
  if [[ $f != Tuned && $f != PlainCount ]]; then
    git -C "$M" show "e9e3b1fa9aa70091d77058950a9a2271e1ce035a:$path" | cmp - "AbcImproved/$f.lean"
  fi
  lean -j4 -o "AbcImproved/$f.olean" "AbcImproved/$f.lean" > "$f.log" 2>&1 || { head -22 "$f.log"; exit 1; }
  echo "AbcImproved/$f RC=0"
done
for f in Standalone Bridge EffectiveBridge; do
  cp "$D7/$f.lean" .
  lean -j4 -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { head -22 "$f.log"; exit 1; }
  echo "$f RC=0"
done
cp "$D7/NegativeImports.lean" .
if lean -j2 NegativeImports.lean > rejected.log 2>&1; then echo 'Unexpected dual import success'; exit 1; fi
grep "environment already contains 'WittVanishing.HasSmallInterpolants'" rejected.log
