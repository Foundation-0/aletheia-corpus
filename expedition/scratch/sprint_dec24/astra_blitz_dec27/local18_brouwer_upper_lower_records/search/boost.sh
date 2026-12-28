export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -eu
cp a45*H.win b45
cp a53*H.win b53
for n in 44 49 50 51 52; do grep -v '^[$]' a$n.*H > b$n; done
for r in {1..24}; do
 for n in 46 47 45 44 53 52 51 50 49; do
  cp b$n start
  ./options "$n" 8 7 2 1 < start > alt
  echo "round $r length $n"
  if ./boost 250000 $((n+r*68)) $((500+2000*(r%6))) $((30*(r%7+1))) <alt; then cp win b$n; fi
 done
done
