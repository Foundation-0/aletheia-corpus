#!/bin/sh
# Build, scan the sources, audit the axioms of every theorem, replay in a fresh kernel.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lake build --wfail >"$work/build.log" 2>&1 || { cat "$work/build.log"; exit 1; }
echo "build: ok, no warnings"

if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|Float|ofReduceBool)\b|#eval|#reduce|Classical\.' \
    AxiomDeletionPhysics.lean; then echo "forbidden token"; exit 1; fi
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|Float|ofReduceBool)\b|#eval|#reduce|Classical\.' \
    ExactRing.lean; then echo "forbidden token"; exit 1; fi
echo "source scan: ok"

audit() {
  sed -n "s/^theorem \([^ :({\[]*\).*/#print axioms $2.\1/p" "$1.lean" >"$work/names"
  { echo "import $1"; cat "$work/names"; } >"$work/audit.lean"
  lake env lean "$work/audit.lean" >"$work/audit.log" 2>&1
  total=$(wc -l <"$work/names")
  clean=$(grep -cE "(does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound|propext, Quot\.sound)\])$" "$work/audit.log")
  [ "$total" -eq "$clean" ] || { grep -vE 'does not depend|\[(propext|Quot\.sound|propext, Quot\.sound)\]' "$work/audit.log"; echo "axiom audit failed in $1"; exit 1; }
  echo "axioms: $clean of $total theorems in $1 use at most propext and Quot.sound"
}
audit ExactRing ExactRing
audit AxiomDeletionPhysics AxiomDeletion

[ "${1:-}" = "--no-replay" ] && { echo "replay: skipped on request"; exit 0; }
lake env leanchecker --fresh AxiomDeletionPhysics
echo "fresh kernel replay: ok"
