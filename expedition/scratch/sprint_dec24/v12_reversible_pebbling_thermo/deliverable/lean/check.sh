#!/bin/sh
# Build, scan the source, print the axioms of every theorem and of every other constant, and replay the compiled
# file in a fresh kernel. Output is deterministic: ./check.sh > ../lean_replay.txt
set -eu
cd "$(dirname "$0")"
export LC_ALL=C LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
f=ReversiblePebblingThermo
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

echo "toolchain: $(cat lean-toolchain)"
echo "source sha256: $(sha256sum "$f.lean" | cut -d' ' -f1)"
lake build --wfail >"$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
echo "build: ok, no warnings"

if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool|trustCompiler|extern|implemented_by|partial|opaque|Float)\b|#eval|debug\.|skipKernelTC' \
    "$f.lean"; then echo "forbidden token"; exit 1; fi
if grep -n '^import' "$f.lean"; then echo "unexpected import"; exit 1; fi
echo "source scan: ok, no forbidden token, no import beyond the default Init"

# Every theorem in the source, with its namespace, goes through #print axioms.
awk '/^namespace /{n[++d]=$2} /^end /{if(d>0 && $2==n[d])d--}
     /^theorem /{p=""; for(i=1;i<=d;i++)p=p n[i] "."; split($2,a,/[({\[:]/); print "#print axioms " p a[1]}' "$f.lean" >"$work/names"
{ echo "import $f"; cat "$work/names"; } >"$work/named.lean"
# The same question asked of the compiled file: all constants, including generated ones.
cat >"$work/all.lean" <<'LEAN'
import Lean
import ReversiblePebblingThermo
open Lean
run_cmd do
  let env ← getEnv
  let some m := env.getModuleIdx? `ReversiblePebblingThermo | throwError "module not found"
  let mut thms : Nat := 0
  let mut others : Nat := 0
  let mut used : NameSet := {}
  for c in env.header.moduleData[m.toNat]!.constants do
    match c with
    | .axiomInfo _ => throwError "axiom declared: {c.name}"
    | .thmInfo _ => thms := thms + 1
    | _ => others := others + 1
    for a in ← Elab.Command.liftCoreM (collectAxioms c.name) do used := used.insert a
  logInfo m!"compiled constants: {thms} theorems and {others} other constants, none an axiom; axioms used overall: {", ".intercalate ((used.toList.map toString).mergeSort (· ≤ ·))}"
LEAN
# Three independent checks, side by side.
lake env lean "$work/named.lean" >"$work/named.log" 2>&1 & p1=$!
lake env lean "$work/all.lean" >"$work/all.log" 2>&1 & p2=$!
p3=
[ "${1:-}" = "--no-replay" ] || { lake env leanchecker --fresh "$f" >"$work/replay.log" 2>&1 & p3=$!; }
bad=0
wait $p1 || bad=1
wait $p2 || bad=1
if [ -z "$p3" ]; then echo "fresh kernel replay: skipped on request"
elif wait $p3; then cat "$work/replay.log"; echo "fresh kernel replay: ok, every declaration accepted again"
else cat "$work/replay.log"; echo "fresh kernel replay: FAILED"; exit 1; fi

# One line per theorem.
tr '\n' ' ' <"$work/named.log" | sed "s/ '\($f\)/\n'\1/g; s/  */ /g; s/ *$//" >"$work/named.txt"; echo >>"$work/named.txt"
total=$(wc -l <"$work/names")
clean=$(grep -cE "^'[^']*'* (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$" "$work/named.txt" || true)
sed 's/^[^ ]*: info: //; s/^.*all.lean:[0-9:]* *//' "$work/all.log"
echo "named theorems: $total, with only propext, Classical.choice, Quot.sound or fewer: $clean"
cat "$work/named.txt"
[ "$bad" -eq 0 ] && [ "$total" -eq "$clean" ] || { echo "axiom audit: FAILED"; exit 1; }
echo "all checks passed"
