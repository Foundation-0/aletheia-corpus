#!/bin/bash
set -e; cd "$(dirname "$0")"
LIB=$(ls $HOME/.venvs/aletheia-gpu/lib/python3.12/site-packages/numpy.libs/libscipy_openblas64_*.so | head -1)
g++ -O3 -march=native -std=c++17 -o mom mom.cpp -lpthread
g++ -O3 -march=native -std=c++17 -o elim elim.cpp
g++ -O3 -march=native -ffast-math -fopenmp -std=c++17 -shared -fPIC -o libipm.so.new ipm.cpp $LIB -Wl,-rpath,$(dirname $LIB); mv libipm.so.new libipm.so; echo built
