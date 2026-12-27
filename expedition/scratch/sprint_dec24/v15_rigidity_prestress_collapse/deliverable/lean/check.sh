#!/usr/bin/env bash
# Builds the project from nothing and audits it. Any failure ends the script with a nonzero status.
#   bash lean/check.sh > lean_replay.txt 2>&1
# 1. no forbidden word and no import from outside the project
# 2. lake build from an empty build directory, where a warning counts as an error
# 3. leanchecker --fresh: the kernel rechecks every declaration, core library included, from an empty environment.
#    Each run covers one module and everything it imports. The two runs go in parallel, and step 4 confirms that
#    together they reach every module that declares anything.
# 4. #print axioms for every theorem declared in the sources
set -euo pipefail
export LC_ALL=C
cd "$(dirname "${BASH_SOURCE[0]}")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
fail() { echo "FAILED: $*"; exit 1; }
# Modules that no other module with declarations imports.
leaves='Examples Suite.CountingSpace'

echo "== toolchain"
lake env lean --version

echo "== sources"
find . -name '*.lean' -not -path './.lake/*' | sed 's|^\./||' | sort > "$work/files"
xargs sha256sum < "$work/files"

echo "== forbidden words and imports"
grep -v '^lakefile.lean$' "$work/files" > "$work/modules"
words='sorry|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by|extern|Float|Mathlib|skipKernelTC|partial|opaque'
if xargs grep -nwE "$words" < "$work/modules"; then fail "forbidden word"; fi
if xargs grep -nE '^ *(public |meta )*import ' < "$work/modules" | grep -vE ':import RigidityCollapse(\.[A-Za-z]+)+$'; then
  fail "import from outside the project"
fi
echo "none in $(wc -l < "$work/modules") modules"

echo "== lake build"
rm -rf .lake/build
lake build --wfail > "$work/build" 2>&1 || { cat "$work/build"; fail "lake build"; }
sed -E 's/ \([0-9.]+m?s\)$//' "$work/build" | sort
if grep -qiE 'warning|error' "$work/build"; then fail "the build log has a warning"; fi

# The names of all theorems whose name stands behind the word `theorem` in a source file, and a test of every other
# constant of the project: no axiom is declared, and none depends on a nonstandard one.
cat > "$work/Names.lean" <<'LEAN'
import Lean
import RigidityCollapse
open Lean
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut constants := 0
  let mut helpers := 0
  -- Imports come before the modules that use them, so one backward pass finds everything the replays reach.
  let mut reached : NameSet := {}
  for leaf in (← IO.getEnv "LEAVES").getD "" |>.splitOn " " do
    reached := reached.insert (`RigidityCollapse ++ leaf.toName)
  for i in [0:env.header.moduleNames.size] do
    let k := env.header.moduleNames.size - 1 - i
    if reached.contains env.header.moduleNames[k]! then
      for used in env.header.moduleData[k]!.imports do reached := reached.insert used.module
  for i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]!
    if module.getRoot != `RigidityCollapse then continue
    unless env.header.moduleData[i]!.constNames.isEmpty || reached.contains module do
      throwError "{module} was not replayed"
    let lines := (← IO.FS.readFile ((module.toString.replace "." "/") ++ ".lean")).splitOn "\n"
    for name in env.header.moduleData[i]!.constNames do
      let some info := env.find? name | throwError "{name} is missing"
      -- The compiler adds helper constants outside the logic, with names no source can declare. The kernel lets no
      -- theorem mention them.
      if (info.isUnsafe || info.isPartial) && name.isInternal then
        helpers := helpers + 1
        continue
      constants := constants + 1
      if info.isAxiom || info.isUnsafe || info.isPartial then throwError "{name} is not a checked definition"
      let used ← collectAxioms name
      unless used.all allowed.contains do throwError "{name} depends on {used}"
      if let .thmInfo _ := info then
        if let some r := declRangeExt.find? env name then
          let line := lines.getD (r.selectionRange.pos.line - 1) ""
          if ((line.take r.selectionRange.pos.column).toString.trimAscii.toString.endsWith "theorem") then
            IO.println s!"theorem {name}"
  IO.println s!"constants {constants}, and {helpers} compiler helpers outside the logic"
LEAN

audit() {
  LEAVES="$leaves" lake env lean "$work/Names.lean" > "$work/names" 2>&1 || { grep -v '^theorem ' "$work/names"; return 1; }
  sed -n 's/^theorem //p' "$work/names" | sort -u > "$work/theorems"
  { echo "import RigidityCollapse"; echo "set_option format.width 100000"
    sed 's/^/#print axioms /' "$work/theorems"; } > "$work/Axioms.lean"
  lake env lean "$work/Axioms.lean" > "$work/axioms" 2>&1 || { cat "$work/axioms"; return 1; }
}

audit > "$work/audit" 2>&1 & names=$!
declare -A replay
for leaf in $leaves; do
  lake env leanchecker --fresh "RigidityCollapse.$leaf" > "$work/replay.$leaf" 2>&1 & replay[$leaf]=$!
done

echo "== leanchecker --fresh"
for leaf in $leaves; do
  status=0; wait "${replay[$leaf]}" || status=$?
  cat "$work/replay.$leaf"
  [ "$status" -eq 0 ] || fail "leanchecker --fresh RigidityCollapse.$leaf ended with status $status"
  echo "ok: RigidityCollapse.$leaf and everything it imports, from an empty environment"
done
audit_ok=0; wait "$names" || audit_ok=$?

echo "== axioms"
cat "$work/audit"
[ "$audit_ok" -eq 0 ] || fail "axiom audit"
echo "every module with declarations was replayed"
cat "$work/axioms"
declared="$(xargs cat < "$work/modules" | grep -cE '^ *theorem ')"
listed="$(wc -l < "$work/theorems")"
printed="$(grep -cE "^'[^']+' (depends on axioms: \[|does not depend on any axioms$)" "$work/axioms")"
[ "$declared" -eq "$listed" ] || fail "$declared theorems in the sources, $listed in the environment"
[ "$declared" -eq "$printed" ] || fail "$declared theorems in the sources, $printed axiom reports"
other="$(sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p' "$work/axioms" | tr ',' '\n' | sed 's/ //g' | sort -u |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
[ -z "$other" ] || fail "nonstandard axioms: $other"

echo "== summary"
echo "modules $(wc -l < "$work/modules")"
echo "theorems $declared"
echo "constants audited $(sed -n 's/^constants //p' "$work/names")"
echo "axioms used: propext, Classical.choice, Quot.sound"
echo "all checks passed"
