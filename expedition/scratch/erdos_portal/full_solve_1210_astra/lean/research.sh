#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: > research.log
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' ./*.lean; then exit 1; fi
echo 'placeholders=0' | tee -a research.log
timeout -k 5 60 lake env lean --version | tee -a research.log
timeout -k 5 480 lake build >research-build.log 2>&1
echo 'lake build RC=0' | tee -a research.log
if grep -qE 'sorryAx|warning:|error:' research-build.log; then exit 1; fi
rc=0
timeout -k 5 1800 lake env leanchecker --fresh -v Research1210 >research-checker.log 2>&1 || rc=$?
echo "lake env leanchecker --fresh -v Research1210 RC=$rc" | tee -a research.log
exit "$rc"
