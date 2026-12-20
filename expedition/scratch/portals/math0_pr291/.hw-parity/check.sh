#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$P"
lean --version
for m in HasseWeilParityDraft ModularityRatDraft; do
  lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$U/lib/$m.olean" "$m.lean" 2>&1 | tee "$U/$m.compile.log"
  printf '%s lean %s\n' "$m" "${PIPESTATUS[0]}"
  test "$(grep -c '^theorem ' "$m.lean")" -eq "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$U/$m.compile.log")"
  leanchecker -v "$m" 2>&1 | tee "$U/$m.leanchecker.log"
  printf '%s leanchecker %s\n' "$m" "${PIPESTATUS[0]}"
done
cd "$U"
for m in HasseWeilRat HasseWeilFEDraft HasseWeilParityDraft ModularityRatDraft; do
  (echo "import $m"; cat CheckBody; if test -f "$m.examples"; then cat "$m.examples"; fi) > "Check$m.lean"
  lean -j2 -DautoImplicit=false -DwarningAsError=true "Check$m.lean" 2>&1 | tee "$m.reimport.log"
  LC_ALL=C sort -u "$m.oai" -o "$m.oai"
done
test "$(wc -l < HasseWeilRat.oai)" -eq 1405
test "$(wc -l < HasseWeilFEDraft.oai)" -eq 1378
for m in HasseWeilParityDraft ModularityRatDraft; do
  cmp "$m.oai" HasseWeilFEDraft.oai
  LC_ALL=C comm -23 "$m.oai" HasseWeilRat.oai >"$m.extra"
  test ! -s "$m.extra"
  echo "$m has the same 1378 OAI dependencies as HasseWeilFEDraft, 0 outside the 1405 in HasseWeilRat"
done
lean -j2 -DautoImplicit=false -DwarningAsError=true Signatures.lean >Signatures.log || { cat Signatures.log; exit 1; }
echo "Exact signature checks passed"
