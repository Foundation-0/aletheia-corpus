#!/usr/bin/env bash
set -eu
mkdir -p build
export TMPDIR="$PWD/build"
compile_cuda_library() {
    nvcc -arch=sm_86 -O3 -std=c++17 -shared -Xcompiler=-fPIC -Xptxas=-v "$@"
}
compile_cuda_library projection.cu -lcublas -o build/projection.so
compile_cuda_library tail.cu -o build/tail.so
if [[ $# == 2 ]]; then
    compile_cuda_library "$1/src/fit.cu" -o build/fit.so
    compile_cuda_library "$1/src/project.cu" -lcublas -o build/decode.so
    compile_cuda_library -DPAIR_TABLE "$2/v4_turbo_lut4.cu" "$2/chunk_lut4_gemv.cu" tail.cu -o build/dory.so
fi
