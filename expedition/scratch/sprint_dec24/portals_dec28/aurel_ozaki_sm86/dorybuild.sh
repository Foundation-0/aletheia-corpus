#!/bin/bash
ref=../../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src
nvcc -arch=sm_86 -O3 -std=c++17 -DPAIR_TABLE -shared -Xcompiler=-fPIC "$ref/v4_turbo_lut4.cu" "$ref/chunk_lut4_gemv.cu" deliverable/tail.cu -o build/dory.so
