#!/bin/bash
# usage: run_all.sh "m n" ...   ; seeds each run with D3-4 (search finds the true maximum if > seed)
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_3_davenport_cube_sup5/work/wallC
for mn in "$@"; do
  set -- $mn
  seed=$(python3 -c "import arith; print(arith.D3($1,$2)-4)")
  ./d5 $1 $2 $seed > logs/run_$1_$2.out 2> logs/run_$1_$2.err
  echo "$(cat logs/run_$1_$2.out) | seed $seed | $(tail -1 logs/run_$1_$2.err)" >> logs/summary.txt
done
