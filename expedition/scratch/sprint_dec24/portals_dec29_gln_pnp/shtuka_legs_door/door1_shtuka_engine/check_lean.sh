#!/usr/bin/env bash
# Pass LEAN=/path/to/lean to use an unpacked toolchain directly.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
compiler=${LEAN:-lean}
file=ShtukaLegsToy.lean
mkdir -p evidence
if grep -nE 'sorry|admit|axiom |unsafe|native_decide' "$file"; then exit 1; fi
version=$("$compiler" --version)
release=$(printf '%s\n' "$version" | sed -n 's/.*version \([0-9.]*\),.*/\1/p')
if [[ -z "$release" ]]; then echo "Unexpected Lean version string" >&2; exit 1; fi
{
  echo "$version"
  sha256sum "$file"
  echo 'lean -DwarningAsError=true -j1 ShtukaLegsToy.lean'
  "$compiler" -DwarningAsError=true -j1 "$file"
  echo 'exit 0'
  {
    cat "$file"
    for decl in WorldToy.valuation WorldToy.assoc WorldToy.symmetry WorldToy.unit_right \
      WorldToy.disjoint_rank WorldToy.reused_site WorldToy.no_uniform_grid \
      exists_extreme two_stage submodular_extreme_modular_step finite_cap_saturation \
      LegMod.balance LegMod.commute LegMod.window LegMod.closed_balance LegMod.line_change \
      Cover.witness Cover.planted_faults; do
      echo "#print axioms DoorOne.$decl"
    done
  } | "$compiler" -DwarningAsError=true -j1 --stdin
  echo 'axiom audit exit 0'
} | tee "evidence/lean-$release.txt"
if grep -q 'sorryAx' "evidence/lean-$release.txt"; then exit 1; fi
