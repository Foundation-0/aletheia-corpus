#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=ScholzeBridgeKramers.lean
oracle=verify_door6_scholze_bridge.py
work=$(mktemp -d ./.check-XXXXXX)
trap 'rm -rf -- "$work"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|assert)\b' "$src" "$oracle"; then
    exit 1
fi
for version in 4.36.0 4.37.1; do
    compiler="$HOME/.elan/toolchains/leanprover--lean4---v$version/bin/lean"
    "$compiler" --version
    "$compiler" -DwarningAsError=true "$src"
    echo "Lean passed with warnings treated as errors"
done
cp "$src" "$work/Audit.lean"
for decl in Kramers.dimension_unique Kramers.independent Kramers.LinearFamily.kramers_plane \
    Kramers.LinearFamily.kramers_parity Kramers.parity_of_cup Turn.rational_kramers \
    Polar.symm Polar.add_left Polar.add_right Polar.scale_left Polar.scale_right \
    Polar.invariant Polar.skew Polar.hermitian Polar.height Polar.turn Polar.H_linear \
    Polar.H_antilinear Counterexample.par Counterexample.sq Counterexample.iso Counterexample.fails \
    Hecke.act_first Hecke.act_second Hecke.cocycle Hecke.flow_act Hecke.separated Hecke.hit Hecke.fixed_meeting Hecke.section_meeting Hecke.sections_distinct \
    Bands.no_landing Bands.no_collision Bands.ordered_path Bands.transport Bands.distinct_labels \
    Grading.no_scale_to_weight; do
    printf '\n#print axioms Door6.%s\n' "$decl" >> "$work/Audit.lean"
done
"$compiler" -DwarningAsError=true "$work/Audit.lean" > "$work/dependencies"
cat "$work/dependencies"
if grep -E 'sorryAx|ofReduceBool|ofReduceNat' "$work/dependencies"; then exit 1; fi
python3 --version
python3 -I -B "$oracle" > "$work/one"
python3 -I -O -B "$oracle" > "$work/two"
python3 -I -B -W error "$oracle" > "$work/three"
cmp "$work/one" "$work/two"
cmp "$work/one" "$work/three"
cat "$work/one"
echo "Python 3/3 byte-identical, SHA-256 of stdout"
sha256sum < "$work/one"
echo "Source fingerprints"
sha256sum "$src" "$oracle" check_door6.sh
