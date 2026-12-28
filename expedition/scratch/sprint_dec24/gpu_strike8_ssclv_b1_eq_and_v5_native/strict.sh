#!/bin/bash
set -eu
for src in deliverable/src/*.cu; do
    echo "strict compile $src"
    nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c "$src" -o "temporary/$(basename "$src").o"
done
