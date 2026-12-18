#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1
: > results.log
if grep -nE '\b(sorry|admit|axiom|native_decide)\b' *.lean; then exit 1; fi
echo 'placeholders=0' >>results.log
timeout -k 5 900 lake build >build.log 2>&1 || { tail -50 build.log; exit 1; }
echo 'lake build RC=0' >>results.log
if grep -Eq 'sorryAx|error:' build.log; then exit 1; fi
sha256sum *.lean lakefile.toml lake-manifest.json lean-toolchain > sources.sha256
rc=0
timeout -k 5 1800 lake env leanchecker --fresh -v Astra1073 >checker.log 2>&1 || rc=$?
echo "lake env leanchecker --fresh -v Astra1073 RC=$rc" >>results.log
cat results.log checker.log
exit "$rc"
