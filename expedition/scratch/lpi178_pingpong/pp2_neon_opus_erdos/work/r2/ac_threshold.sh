#!/bin/bash
# For odd l: p* = least p with p^2-3p >= l (Lemma-2 counting threshold); AC24 uses p_AC = floor(sqrt(l)+7/2).
# Check by exhaustive search that the sum colouring of K_{l+1} has no rainbow K_{p*}, and whether it has a rainbow K_{p*-1}.
for l in $(seq 3 2 45); do
  p=2; while [ $((p*p-3*p)) -lt $l ]; do p=$((p+1)); done
  pac=$(python3 -c "from math import isqrt
l=$l
# floor(sqrt(l)+7/2) = floor((sqrt(4l)+7)/2), exact via isqrt on 4l (sqrt(4l) irrational unless 4l square)
s=isqrt(4*l); print((s+7)//2)")
  r1=$(./rsearch O $l 0 $p | grep -o "found=[0-9]*")
  r0=$(./rsearch O $l 0 $((p-1)) | grep -o "found=[0-9]*")
  echo "l=$l p*=$p (AC: $pac)  K_{p*}: $r1   K_{p*-1}: $r0"
done
