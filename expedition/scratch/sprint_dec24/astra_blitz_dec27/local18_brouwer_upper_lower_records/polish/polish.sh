export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -eu
for r in {91..245}; do
 for n in 48 44 45 46 47 53 51 52 50; do
  if [[ $r -gt 115 && $n -ne 48 && $n -ne 51 && $n -ne 52 && $n -ne 50 ]]; then continue; fi
  cp b$n start
  ./options "$n" 8 7 2 1 < start > alt
  if ./boost 17000 $((n+r*58)) 3000 $((100+r%5*90)) <alt 2>step; then cp win b$n; fi
 done
done
