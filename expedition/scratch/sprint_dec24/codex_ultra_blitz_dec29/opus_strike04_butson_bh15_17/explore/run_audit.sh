#!/bin/bash
# Sequential fresh audit re-runs of core_search (recompiled from audited source).
# Usage: run_audit.sh  (logs to audit_runs/)
cd "$(dirname "$0")"
BIN=./core_search_audited
OUT=audit_runs
mkdir -p "$OUT"

run() { # name args...
  local name="$1"; shift
  echo "=== $(date +%H:%M:%S) START $name: core_search $* ==="
  local t0=$(date +%s)
  "$BIN" "$@" > "$OUT/$name.log" 2> "$OUT/$name.err"
  local rc=$?
  echo "    RC=$rc elapsed=$(( $(date +%s) - t0 ))s $(date +%H:%M:%S) END $name"
}

# n=13 controls (BH(13,12), |G|=12): all abelian groups of order 12
run Z12_ctrl_n13        13 6 : 1
run Z6xZ2_ctrl_n13      13 6 : 0
run Z3xZ2xZ2_ctrl_n13   13 3 2 : 0 0
run Z3xZ2_k01_ctrl_n13  13 3 2 : 0 1
run Z2xZ3_ctrl_n13      13 2 3 : 0 0
# n=7 positive control (BH(7,12), G=Z6)
run Z6_posctrl_n7_k1    7 3 : 1
run Z6_posctrl_n7_k0    7 3 : 0
run Z6_posctrl_n7_k2    7 3 : 2
# n=15 (BH(15,12), |G|=14): Z14 and Z7xZ2
run Z14_n15             15 7 : 1
run Z7xZ2_n15           15 7 : 0
# n=17 (BH(17,12), |G|=16): all five abelian groups of order 16
run Z2^4_n17            17 2 2 2 : 0 0 0
run Z4xZ2xZ2_n17        17 4 2 : 0 0
run Z4xZ4_n17           17 4 2 : 0 1
run Z16_n17             17 8 : 1
run Z8xZ2_n17           17 8 : 0
echo "=== $(date +%H:%M:%S) ALL DONE ==="