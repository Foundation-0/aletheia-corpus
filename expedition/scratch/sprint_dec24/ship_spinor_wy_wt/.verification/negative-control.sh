#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES='' LEAN_NUM_THREADS=1
logs=$(realpath "$1")
fixture=$(mktemp -d "$logs/negative.XXXXXX")
trap 'rm -rf -- "$fixture"' EXIT
cat > "$fixture/FalseControl.lean" <<'LEAN'
import Lean

open Lean Elab Command in
run_cmd liftCoreM <| Lean.addDecl <| .thmDecl {
  name := `spinorWYFalseControl
  levelParams := []
  type := mkConst ``False
  value := mkConst ``True.intro
}
LEAN
lean_bin=$(lake env printenv LEAN)
leanchecker_bin="$(dirname "$lean_bin")/leanchecker"
sysroot=$(lean --print-prefix)
export LEAN_SYSROOT="$sysroot" LEAN_PATH="$fixture"
cd "$fixture"
kernel_rc=0
"$lean_bin" -DwarningAsError=true -o FalseControl.olean FalseControl.lean > "$logs/kernel-negative.log" 2>&1 || kernel_rc=$?
test "$kernel_rc" -eq 1
test ! -e FalseControl.olean
rg -F '(kernel) declaration type mismatch' "$logs/kernel-negative.log"
"$lean_bin" -DwarningAsError=true -Ddebug.skipKernelTC=true -o FalseControl.olean FalseControl.lean > "$logs/negative-fixture-build.log" 2>&1
test ! -s "$logs/negative-fixture-build.log"
replay_rc=0
"$leanchecker_bin" -v FalseControl > "$logs/replay-negative.log" 2>&1 || replay_rc=$?
test "$replay_rc" -eq 1
rg -F "while replaying declaration 'spinorWYFalseControl'" "$logs/replay-negative.log"
rg -F '(kernel) declaration type mismatch' "$logs/replay-negative.log"
printf 'Kernel rc=%s; leanchecker rc=%s\n' "$kernel_rc" "$replay_rc"
