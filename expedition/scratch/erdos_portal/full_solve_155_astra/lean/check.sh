#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
timeout -k 5 300 lake build >build.log 2>&1 || { rc=$?; tail -50 build.log; exit "$rc"; }
echo 'lake build RC=0' >>build.log
timeout -k 5 1200 lake env leanchecker --fresh -v Astra >leanchecker.log 2>&1 || { rc=$?; echo "leanchecker --fresh Astra RC=$rc" >>leanchecker.log; exit "$rc"; }
echo 'leanchecker --fresh Astra RC=0' >>leanchecker.log
cat leanchecker.log
