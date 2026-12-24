#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
leanroot=$(realpath "${SOURCE:-../checkout}/lean")
lib=${1:-$(realpath ../../../portal_lsernau_abc_lean/fc_wt_fermat_catalan/.lake/packages)}
test "$(git -C "$lib/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
cache=$(mktemp -d)
trap 'rm -rf "$cache"' EXIT
export LEAN_PATH="$cache"
for package in "$lib"/*; do export LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"; done
function check_source() { lean +v4.34.1 -DautoImplicit=false "$@"; }
for f in OAI/NumberTheory/{EllipticRank/Statement,RankCircuits/Arithmetic,RankCircuits/Analytic/HW/Radial,EllipticRank/UpperOfArithmetic,BSD/Statement,BSD/Assembly}; do
  mkdir -p "$cache/$(dirname "$f")"
  echo "checking $f"
  check_source -R "$leanroot" -o "$cache/$f.olean" "$leanroot/$f.lean"
done
echo "import OAI.NumberTheory.BSD.Assembly
#print axioms OAI.NumberTheory.BSD.of_bounds
#print OAI.NumberTheory.BSD.MainStatement" > "$cache/Inspect.lean"
check_source "$cache/Inspect.lean"
check_source Adapter.lean
if test "${SLICE_ONLY:-}" = 1; then exit 0; fi
for f in BSD ShaAV ShaFiniteness FunctionFieldBSD TateDivisorsSurface; do
  echo "challenge only $f"
  check_source -R "$leanroot" "$leanroot/ComparatorChallenges/$f.lean"
done
