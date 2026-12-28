#!/bin/bash
set -e
for arch in 86 120; do
 nvcc -arch=sm_$arch -O3 -std=c++17 -DCARBON_TC_MIN_BLOCKS=4 -Xptxas=-v -c upstream_aurel/crates/aurel/ray.cu -o work/ray$arch.o
done
