export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -eu
f=a45.8.7.2577H.win
for n in 46 47 48; do
  k=$(wc -l < "$f")
  dest=a$n.8.7.${k}X
  cp "$f" "$dest"
  ./options "$n" 8 7 0 1 <"$dest" >"$dest.alt"
  ./walk "$dest" 30000 "$n" 
  f=$dest.win
  for r in 1 2 3; do
    k=$(wc -l < "$f")
    dest=a$n.8.7.${k}X$r
    cp "$f" "$dest"
    ./options "$n" 8 7 1 1 <"$dest" >"$dest.alt"
    ./walk "$dest" 100000 "$n"
    if test -f "$dest.win"; then f=$dest.win; else break; fi
  done
  cp "$f" b$n
done
