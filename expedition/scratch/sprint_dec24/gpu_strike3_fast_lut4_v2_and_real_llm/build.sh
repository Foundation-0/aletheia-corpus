#!/bin/bash
set -eu
export TMPDIR="$PWD/build"
g++ -O3 -march=native -ffp-contract=off -shared -fPIC src/ordered.cpp -o build/ordered.so
nvcc -O3 -std=c++17 -arch=sm_86 -Xptxas=-v -shared -Xcompiler=-fPIC src/project.cu -lcublas -o build/project.so
