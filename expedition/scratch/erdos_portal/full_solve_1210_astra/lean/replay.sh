#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: > results.log
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' ./*.lean; then exit 1; fi
echo 'placeholders=0' | tee -a results.log
timeout -k 5 60 lake env lean --version | tee -a results.log
timeout -k 5 480 lake build >build.log 2>&1
echo 'lake build RC=0' | tee -a results.log
if grep -qE 'sorryAx|warning:|error:' build.log; then exit 1; fi
rc=0
timeout -k 5 1800 lake env leanchecker --fresh -v Final1210 >checker.log 2>&1 || rc=$?
echo "lake env leanchecker --fresh -v Final1210 RC=$rc" | tee -a results.log
exit "$rc"
