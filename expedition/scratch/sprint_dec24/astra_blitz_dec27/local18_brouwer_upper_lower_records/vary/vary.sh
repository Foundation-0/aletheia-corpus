export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -eu
for r in {1..68}; do
 for n in 0 1 2 3 4; do
  if [[ $r -ge 22 && $(wc -l < b$n) -lt 3043 ]]; then continue; fi
  cp b$n start
  ./options 48 8 7 2 1 < start > alt
  if ./boost 15000 $((80*n+r*94)) 2500 $((180+r%5*55)) <alt 2>step; then cp win b$n; fi
 done
 wc -l b[0-4]
done
