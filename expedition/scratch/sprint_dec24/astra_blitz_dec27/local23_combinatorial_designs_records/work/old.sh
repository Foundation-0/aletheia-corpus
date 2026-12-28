#!/bin/bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -eu
for spec in "7 6 169 121 15000 69868 1605" "9 6 220 121 15000 13826 3206" "10 6 245 99 15000 37418 6406" "11 6 271 119 20000 20471 6406" "13 6 321 119 20000 12579 12807" "8 6 194 99 15000 205326 6405" "11 7 390 91 15000 39945 6405"; do
 set -- $spec; ./short "$@" >checkpoints/$1.$2 2>/dev/null; cat checkpoints/$1.$2
done
