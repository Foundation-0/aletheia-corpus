#!/usr/bin/env bash
set -eu
export LEAN_PATH=.
run_check() {
  local target=$1
  shift
  local code=0
  for i in {1..55}; do
    code=0
    "$@" >"evidence/$target.out" 2>"evidence/$target.err" || code=$?
    if grep -qs POOL_FULL "evidence/$target.out" "evidence/$target.err"; then sleep 2; else break; fi
  done
  echo "$code" > "evidence/$target.rc"
  echo "$target RC=$code"
  cat "evidence/$target.err"
  if [ "$code" -ne 0 ]; then head -40 "evidence/$target.out"; exit "$code"; fi
}
run_check version python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean --version
run_check lean python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean -o PisotClockLefschetzRigidity.olean PisotClockLefschetzRigidity.lean
if grep -Ei 'warning|sorryAx|ofReduceBool' evidence/lean.out; then exit 1; fi
run_check checker python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- leanchecker --fresh PisotClockLefschetzRigidity
