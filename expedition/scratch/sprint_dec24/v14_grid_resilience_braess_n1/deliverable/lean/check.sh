#!/bin/sh
# Build, scan the source, audit the axioms of every named theorem and of every other constant, and replay
# all modules in a fresh kernel. Output is deterministic: ./check.sh > ../lean_replay.txt
set -eu
cd "$(dirname "$0")"
export LC_ALL=C LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
root=GridResilience
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
files="$root.lean $(sed -n 's/^import GridResilience\.\(.*\)$/GridResilience\/\1.lean/p' $root.lean)"

echo "toolchain: $(cat lean-toolchain)"
[ "$(ls $root/*.lean | wc -l)" -eq "$(($(echo $files | wc -w) - 1))" ] || { echo "a module is not imported by the root"; exit 1; }
lake build --wfail >"$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
echo "lake build: ok, no warnings"

if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool|trustCompiler|extern|implemented_by|partial|opaque|Float|Mathlib)\b|#eval|debug\.|skipKernelTC' \
    $files lakefile.lean; then echo "forbidden token"; exit 1; fi
if grep -nE '^import' $files | grep -vE ':import (Init|GridResilience\.[A-Za-z]+)$'; then echo "forbidden import"; exit 1; fi
echo "source scan: ok, no forbidden token, no import outside Init and this project"

# Every theorem in the source, with its namespace, goes through #print axioms.
for f in $files; do
  awk -v file="$f" '
    /^namespace /{n[++d]=$2} /^end /{if(d>0 && $2==n[d])d--}
    /^(private |protected )?theorem /{t=$2; if($1!="theorem")t=$3; split(t,a,/[({\[:]/); p=""
      if(a[1] ~ /^_root_\./) sub(/^_root_\./,"",a[1]); else for(i=1;i<=d;i++)p=p n[i] "."
      print p a[1]; c++}
    END{printf "%4d theorems  %s\n", c, file > "/dev/stderr"}' "$f" >>"$work/names" 2>>"$work/counts"
done
{ echo "import $root"; sed 's/^/#print axioms /' "$work/names"; } >"$work/named.lean"
# The same question asked of the compiled modules: all constants, including generated ones.
cat >"$work/all.lean" <<'LEAN'
import Lean
import GridResilience
open Lean
run_cmd do
  let env ← getEnv
  let mut mods : Nat := 0
  let mut thms : Nat := 0
  let mut others : Nat := 0
  let mut used : NameSet := {}
  for h : i in [0:env.header.moduleNames.size] do
    unless (`GridResilience).isPrefixOf env.header.moduleNames[i] do continue
    mods := mods + 1
    for c in env.header.moduleData[i]!.constants do
      match c with
      | .axiomInfo _ => throwError "axiom declared: {c.name}"
      | .thmInfo _ => thms := thms + 1
      | _ => others := others + 1
      for a in ← Elab.Command.liftCoreM (collectAxioms c.name) do used := used.insert a
  logInfo m!"compiled constants in {mods} modules: {thms} theorems and {others} others, none an axiom; axioms used overall: {", ".intercalate ((used.toList.map toString).mergeSort (· ≤ ·))}"
LEAN
# The two audits and the replay only read the build, so they run side by side.
# --fresh starts from an empty environment and follows imports, so the root covers every module and Init itself.
lake env lean "$work/named.lean" >"$work/named.log" 2>&1 & p1=$!
lake env lean "$work/all.lean" >"$work/all.log" 2>&1 & p2=$!
lake env leanchecker --fresh "$root" >"$work/replay.log" 2>&1 & p3=$!
bad=0
wait $p1 || bad=1
wait $p2 || bad=1
sed 's/^.*all\.lean:[0-9:]* *info: *//; s/^info: *//' "$work/all.log"

wait $p3 || { cat "$work/replay.log"; echo "fresh kernel replay: FAILED"; exit 1; }
cat "$work/replay.log"
echo "leanchecker --fresh $root: ok, every declaration rechecked from an empty environment"

tr '\n' ' ' <"$work/named.log" | sed "s/ '\(GridResilience\.\)/\n'\1/g; s/  */ /g; s/ *$//" >"$work/named.txt"; echo >>"$work/named.txt"
total=$(sort -u "$work/names" | wc -l)
clean=$(grep -cE "^'[^']*'* (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" "$work/named.txt" || true)
cat "$work/counts"
echo "axioms: $clean of $total named theorems use at most propext, Classical.choice, Quot.sound"
cat "$work/named.txt"
[ "$bad" -eq 0 ] && [ "$total" -eq "$clean" ] && [ "$total" -eq "$(wc -l <"$work/names")" ] || { echo "axiom audit: FAILED"; exit 1; }
echo "all checks passed"
