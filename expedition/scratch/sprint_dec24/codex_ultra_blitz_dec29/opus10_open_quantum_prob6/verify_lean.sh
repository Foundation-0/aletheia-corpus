#!/usr/bin/env bash
# Guarded kernel verification: lake build, then an independent fresh replay with leanchecker.
set -u; ROOT="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$ROOT/receipts"; cd "$ROOT/lean"
s=$(date +%s); timeout 600 lake build > "$ROOT/receipts/lake_build.txt" 2>&1; rc=$?
echo "lake build RC=$rc wall=$(( $(date +%s)-s ))s" | tee -a "$ROOT/receipts/lake_build.txt"; [ $rc -eq 0 ] || exit $rc
s=$(date +%s); LEAN_PATH="$ROOT/lean/.lake/build/lib/lean" timeout 300 "$HOME/.local/bin/leanchecker" --fresh OQP6 > "$ROOT/receipts/leanchecker_fresh.txt" 2>&1; rc=$?
echo "leanchecker --fresh OQP6 RC=$rc wall=$(( $(date +%s)-s ))s" | tee -a "$ROOT/receipts/leanchecker_fresh.txt"; exit $rc
