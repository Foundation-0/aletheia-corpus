#!/usr/bin/env bash
set -euo pipefail
for extra in 1 2; do
(
 for s in 345 355; do
  prefix=runs/z_${s}_${extra}
  ./zwalk "$((20270100+${s}+extra))" 50000000 "$extra" 23 187 95 2 "$prefix.z" < "$s.sign.z" > "$prefix.log"
 done
 k=0
 for f in runs/r1_*.in; do
  ((++k))
  prefix=runs/r3_${k}_${extra}
  ./walk "$((20270110+10*extra+k))" 35000000 "$extra" 29 151 40 1000000 "$prefix" 5 < "$f" > "$prefix.log"
 done
) &
done
wait
