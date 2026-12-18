#!/bin/bash
# 3x R4 parity for both erdos-361 verifiers
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361/studies/erdos-open-progress/erdos-361 || exit 1
rm -rf __pycache__
for f in verify_erdos361_wall.py verify_q3_and_neighbors.py; do
  echo "### $f"
  i=0
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    i=$((i+1))
    out="/tmp/r4_${f}_${i}.out"; err="/tmp/r4_${f}_${i}.err"
    start=$(date +%s)
    PYTHONDONTWRITEBYTECODE=1 python3 $flags "$f" >"$out" 2>"$err"
    rc=$?
    end=$(date +%s)
    sha=$(sha256sum "$out" | cut -d' ' -f1)
    gates=$(grep -E 'GATES:' "$out" | tail -1)
    echo "run$i [$flags] rc=$rc time=$((end-start))s sha256=$sha gates=[$gates]"
  done
  # parity assertion
  s1=$(sha256sum "/tmp/r4_${f}_1.out" | cut -d' ' -f1)
  s2=$(sha256sum "/tmp/r4_${f}_2.out" | cut -d' ' -f1)
  s3=$(sha256sum "/tmp/r4_${f}_3.out" | cut -d' ' -f1)
  if [ "$s1" = "$s2" ] && [ "$s2" = "$s3" ]; then echo "PARITY $f: IDENTICAL ($s1)"; else echo "PARITY $f: MISMATCH $s1 $s2 $s3"; fi
done
echo "pycache count: $(find . -name __pycache__ | wc -l)"
echo "ALL PARITY RUNS DONE"
