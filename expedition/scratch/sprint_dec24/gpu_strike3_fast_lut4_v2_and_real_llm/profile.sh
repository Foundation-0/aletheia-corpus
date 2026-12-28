#!/bin/bash
set -eu
export TMPDIR="$PWD/build"
g++ -std=c++17 -O2 -fPIC -shared -I/opt/cuda/include src/stalls.cpp -L/opt/cuda/lib64 -lcupti -lcuda -o build/stalls.so
