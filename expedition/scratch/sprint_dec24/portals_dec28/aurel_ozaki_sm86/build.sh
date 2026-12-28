#!/bin/bash
set -eu
nvcc -arch=sm_86 -O3 -std=c++17 -shared -Xcompiler=-fPIC -Xptxas=-v deliverable/projection.cu -lcublas -o build/projection.so
src=../../gpu_strike3_fast_lut4_v2_and_real_llm/deliverable/src
nvcc -arch=sm_86 -O3 -std=c++17 -shared -Xcompiler=-fPIC "$src/fit.cu" -o build/fit.so
nvcc -arch=sm_86 -O3 -std=c++17 -shared -Xcompiler=-fPIC "$src/project.cu" -lcublas -o build/decode.so
nvcc -arch=sm_86 -O3 -std=c++17 -shared -Xcompiler=-fPIC deliverable/tail.cu -o build/tail.so
bash dorybuild.sh
