#!/bin/bash
ROOT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/hla
CH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi513_cllc_rgbv/raw_t0/child_work/audit_hla
run_one() {
  d="$1"
  safe=$(echo "$d" | tr '/' '_')
  cd "$ROOT/$d" || { echo "FAIL $d (cd)"; return; }
  start=$(date +%s)
  timeout 280 python3 -B check.py > "$CH/checks/$safe.out" 2>&1
  rc=$?
  end=$(date +%s)
  if [ $rc -eq 0 ]; then echo "PASS $d (${end}-${start}s=$((end-start))s)"; else echo "FAIL $d rc=$rc"; fi
}
export -f run_one
export ROOT CH
{ ls -d worlds/*/ life/*/ learning/*/; } | xargs -P 8 -I{} bash -c 'run_one "$@"' _ {}
