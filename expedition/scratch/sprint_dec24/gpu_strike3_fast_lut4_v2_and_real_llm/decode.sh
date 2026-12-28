#!/bin/bash
set -eu
export TMPDIR="$PWD/build"
nvcc -O3 -std=c++17 -arch=sm_86 -Xptxas=-v -shared -Xcompiler=-fPIC src/project.cu -lcublas -o build/decode.so
