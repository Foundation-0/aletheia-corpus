#!/usr/bin/env bash
# Builds the project from nothing and audits it. Any failure ends the script with a nonzero status.
#   bash lean/check.sh > lean_replay.txt 2>&1
# 1. no forbidden word and no import from outside the project
# 2. lake build from an empty build directory, where a warning counts as an error
# 3. leanchecker --fresh: the kernel rechecks every declaration, core library included, from an empty environment
# 4. #print axioms for every theorem declared in the sources
# 5. the Lean checker and the Python checker give the same verdicts on random altered certificates
# Steps 3 to 5 do not depend on each other and run side by side, in at most four processes.
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=4
cd "$(dirname "${BASH_SOURCE[0]}")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
fail() { echo "FAILED: $*"; exit 1; }
root=PackingGyroFab
tests=../python/test_packing_gyro_fab.py
statement='^ *(@\[simp\] )?theorem '

echo "== toolchain"
lake env lean --version

echo "== sources"
find . -name '*.lean' -not -path './.lake/*' | sed 's|^\./||' | sort > "$work/files"
xargs sha256sum < "$work/files"

echo "== forbidden words and imports"
grep -v '^lakefile.lean$' "$work/files" > "$work/modules"
grep '/Suite/' "$work/modules" > "$work/suite"
grep -v '/Suite/' "$work/modules" > "$work/theory"
words='sorry|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by|extern|Float|Mathlib|skipKernelTC|partial|opaque'
if xargs grep -nwE "$words" < "$work/modules"; then fail "forbidden word"; fi
if xargs grep -nE '^ *(public |meta )*import ' < "$work/modules" | grep -vE ':import PackingGyroFab(\.[A-Za-z]+)+$'; then
  fail "import from outside the project"
fi
echo "none in $(wc -l < "$work/modules") modules"

echo "== lake build"
rm -rf .lake/build
lake build --wfail > "$work/build" 2>&1 || { cat "$work/build"; fail "lake build"; }
sed -E 's/^[^[]*\[[0-9]+\/[0-9]+\] //; s/ \([0-9.]+m?s\)$//' "$work/build" | sort
if grep -qiE 'warning|error' "$work/build"; then fail "the build log has a warning"; fi
echo "warnings 0"

# The names of all theorems whose name stands behind the word `theorem` in a source file, and a test of every
# constant of the project: no axiom is declared, and none depends on a nonstandard one. To run code, the
# compiler adds copies of some definitions, named `_unsafe_rec` or `_impl`, which are not part of the logic. A copy is
# accepted only beside a safe definition of the same name, and no other constant may mention one.
cat > "$work/Names.lean" <<'LEAN'
import Lean
import PackingGyroFab
open Lean
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut constants := 0
  let mut copies := 0
  for i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]!
    if module.getRoot != `PackingGyroFab then continue
    let lines := (← IO.FS.readFile ((module.toString.replace "." "/") ++ ".lean")).splitOn "\n"
    for name in env.header.moduleData[i]!.constNames do
      let some info := env.find? name | throwError "{name} is missing"
      let last := name.replacePrefix name.getPrefix .anonymous
      if (info.isUnsafe || info.isPartial) && [`_unsafe_rec, `_impl].contains last then
        if let some (.defnInfo base) := env.find? name.getPrefix then
          if base.safety == DefinitionSafety.safe then
            copies := copies + 1
            continue
      constants := constants + 1
      if info.isAxiom || info.isUnsafe || info.isPartial then throwError "{name} is not a checked definition"
      for other in info.getUsedConstantsAsSet.toList do
        if let some o := env.find? other then
          if o.isUnsafe || o.isPartial then throwError "{name} mentions {other}"
      let used ← collectAxioms name
      unless used.all allowed.contains do throwError "{name} depends on {used}"
      if let .thmInfo _ := info then
        if let some r := declRangeExt.find? env name then
          let line := lines.getD (r.selectionRange.pos.line - 1) ""
          if ((line.take r.selectionRange.pos.column).toString.trimAscii.toString.endsWith "theorem") then
            IO.println s!"theorem {name}"
  IO.println s!"constants {constants}"
  IO.println s!"copies {copies}"
LEAN

audit() {
  lake env lean "$work/Names.lean" > "$work/names" 2>&1 || { cat "$work/names"; return 1; }
  sed -n 's/^theorem //p' "$work/names" | sort -u > "$work/theorems"
  { echo "import PackingGyroFab"; echo "set_option format.width 100000"
    sed 's/^/#print axioms /' "$work/theorems"; } > "$work/Axioms.lean"
  lake env lean "$work/Axioms.lean" > "$work/axioms" 2>&1 || { cat "$work/axioms"; return 1; }
}

mutants() {
  local parts=3 k job jobs=()
  python3 -I -B "$tests" --mutant-verdicts > "$work/python_verdicts" || return 1
  for ((k = 0; k < parts; k++)); do
    { python3 -I -B "$tests" --mutants "$k" "$parts" > "$work/Mutants$k.lean" &&
      lake env lean "$work/Mutants$k.lean" > "$work/lean_verdicts$k" 2>&1; } & jobs+=($!)
  done
  for job in "${jobs[@]}"; do wait "$job" || return 1; done
  sort -n "$work"/lean_verdicts[0-9] > "$work/lean_verdicts"
  cmp "$work/lean_verdicts" "$work/python_verdicts"
}

lake env leanchecker --fresh "$root" > "$work/replay" 2>&1 & replay=$!
{ audit && mutants; } > "$work/audit" 2>&1 & rest=$!
replay_ok=0; wait "$replay" || replay_ok=$?
rest_ok=0; wait "$rest" || rest_ok=$?

echo "== leanchecker --fresh $root"
cat "$work/replay"
[ "$replay_ok" -eq 0 ] || fail "leanchecker ended with status $replay_ok"
echo "ok: every declaration rechecked from an empty environment (compiler copies are not part of the logic)"

echo "== axioms"
cat "$work/audit"
[ "$rest_ok" -eq 0 ] || fail "axiom audit or comparison with Python"
cat "$work/axioms"
count() { xargs cat < "$1" | grep -cE "$statement"; }
declared="$(count "$work/modules")"
listed="$(wc -l < "$work/theorems")"
printed="$(grep -cE "^'.+' (depends on axioms: \[|does not depend on any axioms$)" "$work/axioms")"
[ "$declared" -eq "$listed" ] || fail "$declared theorems in the sources, $listed in the environment"
[ "$declared" -eq "$printed" ] || fail "$declared theorems in the sources, $printed axiom reports"
other="$(sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p' "$work/axioms" | tr ',' '\n' | sed 's/ //g' | sort -u |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
[ -z "$other" ] || fail "nonstandard axioms: $other"

echo "== random altered certificates"
echo "verdicts compared $(wc -l < "$work/lean_verdicts"), differences 0"
echo "accepted by both $(grep -cE '^[0-9]+$' "$work/lean_verdicts"), rejected with the same tags $(grep -cE '^[0-9]+ ' "$work/lean_verdicts")"
echo "sha256 $(sha256sum < "$work/lean_verdicts" | cut -d' ' -f1)"

echo "== theorems per module"
while read -r file; do echo "$(grep -cE "$statement" "$file" || true) $file"; done < "$work/modules"

echo "== summary"
echo "modules $(wc -l < "$work/modules")"
echo "theory theorems $(count "$work/theory")"
echo "certificate suite theorems $(count "$work/suite")"
echo "theorems $declared"
echo "theorems without any axiom $(grep -c 'does not depend on any axioms$' "$work/axioms" || true)"
echo "theorems without Classical.choice $(grep -vc 'Classical\.choice' "$work/axioms" || true)"
echo "constants audited $(sed -n 's/^constants //p' "$work/names")"
echo "compiler copies outside the logic $(sed -n 's/^copies //p' "$work/names")"
echo "axioms used: $(sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p' "$work/axioms" | tr ',' '\n' | sed 's/ //g' | sort -u | paste -sd' ')"
echo "all checks passed"
