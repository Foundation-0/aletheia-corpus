#!/bin/bash
# Baseline 3x R4 replay of candidate scripts from read-only snapshot.
S=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/kagome_kitaev_blinded_r1
L=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/kagome_kitaev_blinded_audit_r1/logs
export CUDA_VISIBLE_DEVICES=""
cd /tmp
for s in verify_kagome_kitaev_lti mutate_kagome_kitaev_lti; do
  i=0
  for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    i=$((i+1))
    python3 $flags $S/$s.py > $L/$s.r$i.out 2> $L/$s.r$i.err; echo "rc=$?" > $L/$s.r$i.rc
  done
done
#python3 -I -B $S/verify_kagome_kitaev_lti.py --torus-check > $L/torus.out 2> $L/torus.err; echo "rc=$?" > $L/torus.rc
#python3 -I -B $S/check_periodic_tiles.py > $L/tiles.out 2> $L/tiles.err; echo "rc=$?" > $L/tiles.rc
#python3 -I -B $S/compare_bounds.py > $L/compare.out 2> $L/compare.err; echo "rc=$?" > $L/compare.rc
echo DONE > $L/replay.done
