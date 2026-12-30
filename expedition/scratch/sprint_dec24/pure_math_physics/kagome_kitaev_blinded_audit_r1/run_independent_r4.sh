#!/bin/bash
# 3x R4 replay of the independent recheck.
W=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kagome_kitaev_blinded_audit_r1
export CUDA_VISIBLE_DEVICES=""
cd /tmp
i=0
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  i=$((i+1)); s=$(date +%s)
  python3 $flags $W/independent_kagome_kitaev_recheck.py > $W/logs/independent.r$i.out 2> $W/logs/independent.r$i.err
  echo "rc=$? elapsed=$(( $(date +%s)-s ))s" > $W/logs/independent.r$i.rc
done
