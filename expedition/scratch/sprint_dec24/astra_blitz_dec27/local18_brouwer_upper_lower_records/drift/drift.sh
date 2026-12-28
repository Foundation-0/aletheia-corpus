export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -eu
for r in {1..90}; do
 for n in 44 45 46 47 52 51 50 49 53; do
  if [[ $r -gt 18 && $n -ge 49 && $n -le 52 ]]; then continue; fi
  cp b$n start
  ./options "$n" 8 7 2 1 < start > alt
  if ./boost 12000 $((n+r*58)) 3000 $((100+r%5*90)) <alt 2>step; then cp win b$n; fi
 done
done
