#!/bin/bash
# Remaining n=17 audit runs (sequential), logs to audit_runs/
cd "$(dirname "$0")"
BIN=./core_search_audited
OUT=audit_runs
run() {
  local name="$1"; shift
  local t0=$(date +%s)
  echo "=== $(date +%H:%M:%S) START $name: core_search $* ==="
  "$BIN" "$@" > "$OUT/$name.log" 2> "$OUT/$name.err"
  local rc=$?
  echo "    RC=$rc elapsed=$(( $(date +%s) - t0 ))s $(date +%H:%M:%S) END $name"
}
run Z2^4_n17     17 2 2 2 : 0 0 0
run Z4xZ2xZ2_n17 17 4 2 : 0 0
run Z4xZ4_n17    17 4 2 : 0 1
run Z16_n17      17 8 : 1
run Z8xZ2_n17    17 8 : 0
echo "=== $(date +%H:%M:%S) ALL N17 DONE ==="