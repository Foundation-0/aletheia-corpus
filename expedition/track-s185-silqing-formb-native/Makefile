# SPDX-License-Identifier: Apache-2.0
# Silqing (Track S185 / EXP-Q83) Bare-Metal sm_86 + i9 AVX-512 Build & Audit Makefile
# Builds strictly into /tmp/s185_build/ so source tree stays 0-ELF, 0-weights.

SHELL := /bin/bash
GCC ?= gcc
NVCC ?= nvcc
CUOBJDUMP ?= cuobjdump
CUDA_ARCH ?= -arch=sm_86
HOST_WARN := -Wall,-Wextra,-Werror

AVX512_CFLAGS := -O3 -march=native -mavx512f -mavx512bw -mavx512dq -std=c11 -Wall -Wextra -Werror -pthread
NVCC_FLAGS := $(CUDA_ARCH) -O3 -std=c++20 --ptxas-options=-v --Werror all-warnings -Xcompiler $(HOST_WARN)

.PHONY: all compile-avx512 compile-cuda audit-sass test-cpu clean

all: compile-avx512 compile-cuda audit-sass test-cpu

/tmp/s185_build:
	mkdir -p /tmp/s185_build

compile-avx512: /tmp/s185_build
	CUDA_VISIBLE_DEVICES="" $(GCC) $(AVX512_CFLAGS) silqing_avx512.c -lm -o /tmp/s185_build/silqing_avx512_test
	CUDA_VISIBLE_DEVICES="" $(GCC) $(AVX512_CFLAGS) -fPIC -DSILQING_AVX512_LIB -c silqing_avx512.c -o /tmp/s185_build/silqing_avx512.o

compile-cuda: /tmp/s185_build compile-avx512
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS) -c silqing_kernels_sm86.cu -o /tmp/s185_build/silqing_kernels_sm86.o 2> /tmp/s185_build/ptxas_kernels.log
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS) -c silqing_bench_sm86.cu -o /tmp/s185_build/silqing_bench_sm86.o 2> /tmp/s185_build/ptxas_bench.log
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(CUDA_ARCH) -O3 -std=c++20 -Xcompiler $(HOST_WARN),-pthread /tmp/s185_build/silqing_bench_sm86.o /tmp/s185_build/silqing_avx512.o -lm -ldl -lpthread -o /tmp/s185_build/silqing_bench_sm86

audit-sass: compile-cuda
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass /tmp/s185_build/silqing_kernels_sm86.o > /tmp/s185_build/silqing_kernels_sm86.sass
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass /tmp/s185_build/silqing_bench_sm86.o > /tmp/s185_build/silqing_bench_sm86.sass
	@cat /tmp/s185_build/ptxas_kernels.log
	@cat /tmp/s185_build/ptxas_bench.log
	@ldl_k=$$(grep -cE '\bLDL\b' /tmp/s185_build/silqing_kernels_sm86.sass || true); \
	stl_k=$$(grep -cE '\bSTL\b' /tmp/s185_build/silqing_kernels_sm86.sass || true); \
	ldl_b=$$(grep -cE '\bLDL\b' /tmp/s185_build/silqing_bench_sm86.sass || true); \
	stl_b=$$(grep -cE '\bSTL\b' /tmp/s185_build/silqing_bench_sm86.sass || true); \
	echo "SASS_AUDIT: KERNELS(LDL=$${ldl_k},STL=$${stl_k}) BENCH(LDL=$${ldl_b},STL=$${stl_b})"; \
	test "$${ldl_k}" = "0" && test "$${stl_k}" = "0" && test "$${ldl_b}" = "0" && test "$${stl_b}" = "0"

test-cpu: compile-avx512 compile-cuda audit-sass
	CUDA_VISIBLE_DEVICES="" /tmp/s185_build/silqing_avx512_test --self-test
	CUDA_VISIBLE_DEVICES="" /tmp/s185_build/silqing_bench_sm86 --cpu-selftest

clean:
	rm -f /tmp/s185_build/silqing_avx512_test /tmp/s185_build/silqing_avx512.o \
	      /tmp/s185_build/silqing_kernels_sm86.o /tmp/s185_build/silqing_bench_sm86.o \
	      /tmp/s185_build/silqing_bench_sm86 /tmp/s185_build/ptxas_kernels.log \
	      /tmp/s185_build/ptxas_bench.log /tmp/s185_build/silqing_kernels_sm86.sass \
	      /tmp/s185_build/silqing_bench_sm86.sass \
	      /tmp/s185_build/arena_selftest /tmp/s185_build/arena_selftest.o
	@if [ -d /tmp/s185_build ]; then rmdir /tmp/s185_build 2>/dev/null || true; fi
