#!/usr/bin/env bash
# shards.sh ROOT LOGDIR JOBS [mode ...]: every test module in every mode, one process each, JOBS at a time.
ROOT=$1 LOG=$2 JOBS=$3; shift 3; MODES=("$@"); [ ${#MODES[@]} = 0 ] && MODES=("-I -B" "-I -O -B" "-I -B -W error")
rm -rf "$LOG"; mkdir -p "$LOG"; export ROOT LOG
one() { m=$1 f=$2 t=${m// /}; b=$(basename "$f" .py); s=$(date +%s)
 (cd "$ROOT" && timeout 900 python3 $m - "$b" >"$LOG/$b$t.log" 2>&1 <<'PY'
import sys, os, unittest
r=os.environ["ROOT"]; sys.path.insert(0,r); sys.path.insert(0,r+"/tests")
s=unittest.TestLoader().discover(r+"/tests",pattern=sys.argv[1]+".py")
x=unittest.TextTestRunner(verbosity=1).run(s); raise SystemExit(0 if x.wasSuccessful() else 1)
PY
 ); rc=$?; n=$(grep -oE '^Ran [0-9]+' "$LOG/$b$t.log" | cut -d' ' -f2); sk=$(grep -oE 'skipped=[0-9]+' "$LOG/$b$t.log" | cut -d= -f2)
 printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$rc" "${n:-0}" "${sk:-0}" "$t" "$(( $(date +%s) - s ))" "$b" >> "$LOG/summary.tsv"; }
export -f one
for m in "${MODES[@]}"; do for f in "$ROOT"/tests/test_*.py; do printf '%s\0%s\0' "$m" "$f"; done; done | xargs -0 -n2 -P"$JOBS" bash -c 'one "$1" "$2"' _
awk -F'\t' '{n[$4]+=$2;s[$4]+=$3;if($1!=0){bad++;print "FAIL",$0}}END{for(k in n)print k,"tests="n[k],"skipped="s[k];print "failed_shards="bad+0}' "$LOG/summary.tsv"
sort -t$'\t' -k5 -rn "$LOG/summary.tsv" | head -4
