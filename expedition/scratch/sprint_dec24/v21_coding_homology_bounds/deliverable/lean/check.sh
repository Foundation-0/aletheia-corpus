#!/usr/bin/env bash
# Builds the project from nothing and audits it. Any failure ends the script with a nonzero status.
#   bash lean/check.sh           check, and compare the axioms with lean_axioms_receipt.txt
#   bash lean/check.sh --write   check, and write lean_axioms_receipt.txt
# 1. no forbidden word and no import from outside the project
# 2. lake build from an empty build directory, where a warning counts as an error
# 3. leanchecker --fresh: the kernel rechecks every declaration, core library included, from an empty environment
# 4. #print axioms for every theorem declared in the sources
# 5. the kernel confirms the verdicts of the Python checker on 1200 randomly changed certificates
# Steps 3 to 5 do not depend on each other and run side by side, all six jobs at once, about 1 GB each.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "${BASH_SOURCE[0]}")"
receipt=lean_axioms_receipt.txt
mode="${1:-}"
case "$mode" in "" | --write) ;; *) echo "usage: bash check.sh [--write]"; exit 2 ;; esac
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
fail() { echo "FAILED: $*"; exit 1; }
root=CodingHomology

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
if xargs grep -nE '^ *(public |meta )*import ' < "$work/modules" | grep -vE ':import CodingHomology(\.[A-Za-z]+)+$'; then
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
import CodingHomology
open Lean
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut constants := 0
  let mut copies := 0
  for i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]!
    if module.getRoot != `CodingHomology then continue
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

# Long reports are wrapped; a line that starts with a space continues the one before.
joined() { awk 'NR > 1 && !/^ / { print line; line = "" } { line = line $0 } END { print line }'; }

audit() {
  lake env lean "$work/Names.lean" > "$work/names" 2>&1 || { cat "$work/names"; return 1; }
  sed -n 's/^theorem //p' "$work/names" | sort -u > "$work/theorems"
  { echo "import CodingHomology"; echo "set_option format.width 100000"
    sed 's/^/#print axioms /' "$work/theorems"; } > "$work/Axioms.lean"
  lake env lean "$work/Axioms.lean" > "$work/wrapped" 2>&1 || { cat "$work/wrapped"; return 1; }
  joined < "$work/wrapped" > "$work/axioms"
}

mutants() {
  python3 -I -B ../python/test_coding_homology.py --mutants "$1" > "$work/Mutants$1.lean" &&
    lake env lean "$work/Mutants$1.lean" > "$work/mutants$1" 2>&1
}

replay() { lake env leanchecker --fresh -v "$root" > "$work/replay" 2>&1; }

# A queue for the jobs. Every job leaves its exit status in a file.
job() {
  local status=0
  case "$1" in
    replay) replay || status=$? ;;
    audit) audit > "$work/audit" 2>&1 || status=$? ;;
    *) mutants "$1" || status=$? ;;
  esac
  echo "$status" > "$work/status_$1"
}
export -f job replay audit mutants joined
export work root
printf '%s\n' replay audit 1 2 3 4 | xargs -P 6 -I{} bash -c 'set -uo pipefail; job "$1"' _ {}
replay_ok="$(cat "$work/status_replay")"
audit_ok="$(cat "$work/status_audit")"
mutants_ok="$(cat "$work"/status_[1-4] | sort -n | tail -n 1)"

echo "== leanchecker --fresh $root"
tail -n 5 "$work/replay"
[ "$replay_ok" -eq 0 ] || fail "leanchecker ended with status $replay_ok"
echo "ok: every declaration rechecked from an empty environment (compiler copies are not part of the logic)"

echo "== axioms"
cat "$work/audit"
[ "$audit_ok" -eq 0 ] || fail "axiom audit"
pattern='^ *(@\[[a-z, ]+\] *)?theorem '
count() { xargs cat < "$1" | grep -cE "$pattern"; }
declared="$(count "$work/modules")"
listed="$(wc -l < "$work/theorems")"
printed="$(grep -cE "^'.+' (depends on axioms: \[|does not depend on any axioms$)" "$work/axioms")"
[ "$declared" -eq "$listed" ] || fail "$declared theorems in the sources, $listed in the environment"
[ "$declared" -eq "$printed" ] || fail "$declared theorems in the sources, $printed axiom reports"
other="$(sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p' "$work/axioms" | tr ',' '\n' | sed 's/ //g' | sort -u |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
[ -z "$other" ] || fail "nonstandard axioms: $other"

echo "== random changes"
cat "$work"/mutants? | joined
[ "$mutants_ok" -eq 0 ] || fail "Lean and Python disagree on a changed certificate"
agreed="$(cat "$work"/Mutants?.lean | grep -cE '^    \.(accepted|rejected|refused)')"
if cat "$work"/mutants? | joined | sed -E 's/, (propext|Classical\.choice|Quot\.sound)//g; s/\[(propext|Classical\.choice|Quot\.sound)\]$/ok/' |
  grep -vE ' ok$|does not depend on any axioms$'; then fail "nonstandard axioms in the comparison"; fi
[ "$agreed" -eq 1200 ] || fail "$agreed comparisons instead of 1200"
for part in 1 2 3 4; do tail -n 1 "$work/Mutants$part.lean" | sed 's/^-- //'; done

summary() {
  echo "modules $(wc -l < "$work/modules")"
  echo "theory theorems $(count "$work/theory")"
  echo "certificate verdict theorems $(count "$work/suite")"
  echo "theorems $declared"
  echo "theorems without any axiom $(grep -cE 'does not depend on any axioms$' "$work/axioms")"
  echo "theorems with forbidden axioms 0"
  echo "constants audited $(sed -n 's/^constants //p' "$work/names")"
  echo "compiler copies outside the logic $(sed -n 's/^copies //p' "$work/names")"
  echo "axioms used: $(sed -n 's/.*depends on axioms: \[\(.*\)\]$/\1/p' "$work/axioms" | tr ',' '\n' | sed 's/ //g' | sort -u | paste -sd ' ')"
}
{
  echo "Axioms of every theorem, as printed by '#print axioms' in Lean 4.37.1. Written by check.sh."
  echo
  echo "== summary"
  summary
  echo
  echo "== theorems per module"
  while read -r file; do echo "$(grep -cE "$pattern" "$file" || true) $file"; done < "$work/modules"
  echo
  echo "== axioms per theorem"
  cat "$work/axioms"
} > "$work/receipt"
if grep -q '[/]home/' "$work/receipt"; then fail "a host path in the receipt"; fi
if [ "$mode" = --write ]; then cp "$work/receipt" "$receipt"; fi
cmp "$work/receipt" "$receipt" || fail "$receipt differs from this run"

echo "== summary"
summary
echo "random changes confirmed by the kernel $agreed"
echo "all checks passed"
