#!/bin/bash
set -eu
nvcc -O3 -arch=sm_86 --shared -Xcompiler=-fPIC --ptxas-options=-v ih4_exact.cu -o "$HOME/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/.work/ih4_exact.so"
