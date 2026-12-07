# SPDX-License-Identifier: Apache-2.0
# Silqing V2 (Track S186 / EXP-Q86-V2) Bare-Metal sm_86 + i9 AVX-512 Build & Audit Makefile
# Builds strictly into /tmp/s186_build/ so source tree stays 0-ELF, 0-weights, 0-__pycache__.

SHELL := /bin/bash
GCC ?= gcc
NVCC ?= nvcc
CUOBJDUMP ?= cuobjdump
CUDA_ARCH ?= -arch=sm_86
HOST_WARN := -Wall,-Wextra,-Werror
BUILD_DIR := /tmp/s186_build

AVX512_CFLAGS := -O3 -fno-math-errno -march=native -mavx512f -mavx512bw -mavx512dq -mavx512vl -mavx512vnni -mavx512bitalg -mavx512vpopcntdq -std=c11 -Wall -Wextra -Werror -pthread
NVCC_FLAGS := $(CUDA_ARCH) -O3 -std=c++20 --ptxas-options=-v --Werror all-warnings -Xcompiler $(HOST_WARN)

.PHONY: all compile-avx512 compile-cuda compile-shared audit-sass test-cpu clean

all: compile-avx512 compile-cuda compile-shared audit-sass test-cpu

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

compile-avx512: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(GCC) $(AVX512_CFLAGS) silqing_avx512.c -lm -o $(BUILD_DIR)/silqing_avx512_test
	CUDA_VISIBLE_DEVICES="" $(GCC) $(AVX512_CFLAGS) -fPIC -DSILQING_AVX512_LIB -c silqing_avx512.c -o $(BUILD_DIR)/silqing_avx512.o

compile-cuda: $(BUILD_DIR) compile-avx512
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS) -c silqing_kernels_sm86.cu -o $(BUILD_DIR)/silqing_kernels_sm86.o 2> $(BUILD_DIR)/ptxas_kernels.log
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS) -c silqing_bench_sm86.cu -o $(BUILD_DIR)/silqing_bench_sm86.o 2> $(BUILD_DIR)/ptxas_bench.log
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(CUDA_ARCH) -O3 -std=c++20 -Xcompiler $(HOST_WARN),-pthread $(BUILD_DIR)/silqing_bench_sm86.o $(BUILD_DIR)/silqing_avx512.o -lm -ldl -lpthread -o $(BUILD_DIR)/silqing_bench_sm86

compile-shared: $(BUILD_DIR) compile-avx512
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(CUDA_ARCH) -O3 -std=c++20 -Xcompiler -fPIC,$(HOST_WARN),-pthread -shared -DSILQING_SHARED_LIB -I . silqing_bench_sm86.cu $(BUILD_DIR)/silqing_avx512.o -lm -ldl -lpthread -o $(BUILD_DIR)/libsilqing_v2.so

audit-sass: compile-cuda
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass $(BUILD_DIR)/silqing_kernels_sm86.o > $(BUILD_DIR)/silqing_kernels_sm86.sass
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass $(BUILD_DIR)/silqing_bench_sm86.o > $(BUILD_DIR)/silqing_bench_sm86.sass
	@cat $(BUILD_DIR)/ptxas_kernels.log
	@cat $(BUILD_DIR)/ptxas_bench.log
	@ldl_k=$$(grep -cE '\bLDL\b' $(BUILD_DIR)/silqing_kernels_sm86.sass || true); \
	stl_k=$$(grep -cE '\bSTL\b' $(BUILD_DIR)/silqing_kernels_sm86.sass || true); \
	ldl_b=$$(grep -cE '\bLDL\b' $(BUILD_DIR)/silqing_bench_sm86.sass || true); \
	stl_b=$$(grep -cE '\bSTL\b' $(BUILD_DIR)/silqing_bench_sm86.sass || true); \
	echo "SASS_AUDIT: KERNELS(LDL=$${ldl_k},STL=$${stl_k}) BENCH(LDL=$${ldl_b},STL=$${stl_b})"; \
	test "$${ldl_k}" = "0" && test "$${stl_k}" = "0" && test "$${ldl_b}" = "0" && test "$${stl_b}" = "0"

test-cpu: compile-avx512 compile-cuda audit-sass
	CUDA_VISIBLE_DEVICES="" $(BUILD_DIR)/silqing_avx512_test --self-test
	CUDA_VISIBLE_DEVICES="" $(BUILD_DIR)/silqing_bench_sm86 --cpu-selftest

clean:
	rm -f /tmp/s186_build/silqing_avx512_test /tmp/s186_build/silqing_avx512.o \
	      /tmp/s186_build/silqing_kernels_sm86.o /tmp/s186_build/silqing_bench_sm86.o \
	      /tmp/s186_build/silqing_bench_sm86 /tmp/s186_build/libsilqing_v2.so \
	      /tmp/s186_build/ptxas_kernels.log /tmp/s186_build/ptxas_bench.log \
	      /tmp/s186_build/silqing_kernels_sm86.sass /tmp/s186_build/silqing_bench_sm86.sass \
	      /tmp/s186_build/stage2_ref.npz /tmp/s186_build/arena_selftest /tmp/s186_build/arena_selftest.o
	rm -rf __pycache__
	@if [ -d /tmp/s186_build ]; then rmdir /tmp/s186_build 2>/dev/null || true; fi
