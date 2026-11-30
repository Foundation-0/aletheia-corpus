# SPDX-License-Identifier: Apache-2.0
# Silqing-2.0 (Track S232 / EXP-S232-SILQING-2-0) Bare-Metal sm_86 + i9 AVX-512 Build & Audit Makefile
# Builds strictly into /tmp/s232_build/ so source tree stays 0-ELF, 0-weights, 0-__pycache__.

SHELL := /bin/bash
GCC ?= gcc
NVCC ?= nvcc
CUOBJDUMP ?= cuobjdump
CUDA_ARCH ?= -arch=sm_86
HOST_WARN := -Wall,-Wextra,-Werror
BUILD_DIR := /tmp/s232_build

AVX512_CFLAGS := -O3 -fno-math-errno -march=native -mavx512f -mavx512bw -mavx512dq -mavx512vl -mavx512vnni -mavx512bitalg -mavx512vpopcntdq -std=c11 -Wall -Wextra -Werror -pthread
ASAN_CFLAGS := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -march=native -mavx512f -mavx512bw -mavx512dq -mavx512vl -mavx512vnni -mavx512bitalg -mavx512vpopcntdq -std=c11 -Wall -Wextra -Werror -pthread
NVCC_FLAGS := $(CUDA_ARCH) -O3 -std=c++20 --ptxas-options=-v --Werror all-warnings -Xcompiler $(HOST_WARN)

.PHONY: all compile-avx512 compile-cuda compile-shared audit-sass test-cpu test-asan clean

all: compile-avx512 compile-cuda compile-shared audit-sass test-cpu test-asan

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

compile-avx512: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(GCC) $(AVX512_CFLAGS) silqing_avx512.c -lm -o $(BUILD_DIR)/silqing_avx512_test
	CUDA_VISIBLE_DEVICES="" $(GCC) $(AVX512_CFLAGS) -fPIC -DSILQING_AVX512_LIB -c silqing_avx512.c -o $(BUILD_DIR)/silqing_avx512.o
	CUDA_VISIBLE_DEVICES="" $(GCC) $(AVX512_CFLAGS) -fPIC -DSILQING_AVX512_LIB -shared silqing_avx512.c -lm -o $(BUILD_DIR)/libsilqing_avx512.so

compile-cuda: $(BUILD_DIR) compile-avx512
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS) -c silqing_kernels_sm86.cu -o $(BUILD_DIR)/silqing_kernels_sm86.o 2> $(BUILD_DIR)/ptxas_kernels.log
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS) -c silqing_bench_sm86.cu -o $(BUILD_DIR)/silqing_bench_sm86.o 2> $(BUILD_DIR)/ptxas_bench.log
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(CUDA_ARCH) -O3 -std=c++20 -Xcompiler $(HOST_WARN),-pthread $(BUILD_DIR)/silqing_bench_sm86.o $(BUILD_DIR)/silqing_avx512.o -lm -ldl -lpthread -o $(BUILD_DIR)/silqing_bench_sm86

compile-shared: $(BUILD_DIR) compile-avx512
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS),-fPIC,-pthread -shared -DSILQING_SHARED_LIB -I . silqing_bench_sm86.cu $(BUILD_DIR)/silqing_avx512.o -lm -ldl -lpthread -o $(BUILD_DIR)/libsilqing_s232.so 2> $(BUILD_DIR)/ptxas_shared.log

audit-sass: compile-cuda compile-shared
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass $(BUILD_DIR)/silqing_kernels_sm86.o > $(BUILD_DIR)/silqing_kernels_sm86.sass
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass $(BUILD_DIR)/silqing_bench_sm86.o > $(BUILD_DIR)/silqing_bench_sm86.sass
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass $(BUILD_DIR)/libsilqing_s232.so > $(BUILD_DIR)/silqing_shared_sm86.sass
	@ldl_k=$$(grep -cE '\bLDL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/silqing_kernels_sm86.sass || true); \
	stl_k=$$(grep -cE '\bSTL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/silqing_kernels_sm86.sass || true); \
	ldl_b=$$(grep -cE '\bLDL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/silqing_bench_sm86.sass || true); \
	stl_b=$$(grep -cE '\bSTL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/silqing_bench_sm86.sass || true); \
	ldl_s=$$(grep -cE '\bLDL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/silqing_shared_sm86.sass || true); \
	stl_s=$$(grep -cE '\bSTL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/silqing_shared_sm86.sass || true); \
	echo "SASS_AUDIT: KERNELS(LDL=$${ldl_k},STL=$${stl_k}) BENCH(LDL=$${ldl_b},STL=$${stl_b}) SHARED(LDL=$${ldl_s},STL=$${stl_s})"; \
	test "$${ldl_k}" = "0" && test "$${stl_k}" = "0" && test "$${ldl_b}" = "0" && test "$${stl_b}" = "0" && test "$${ldl_s}" = "0" && test "$${stl_s}" = "0"

test-cpu: compile-avx512 compile-cuda compile-shared audit-sass
	CUDA_VISIBLE_DEVICES="" $(BUILD_DIR)/silqing_avx512_test --self-test
	CUDA_VISIBLE_DEVICES="" $(BUILD_DIR)/silqing_bench_sm86 --cpu-selftest

test-asan: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(GCC) $(ASAN_CFLAGS) silqing_avx512.c -lm -o $(BUILD_DIR)/silqing_avx512_asan
	CUDA_VISIBLE_DEVICES="" ASAN_OPTIONS=detect_leaks=1:halt_on_error=1:abort_on_error=1 UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 $(BUILD_DIR)/silqing_avx512_asan --self-test 2> $(BUILD_DIR)/asan_stderr.txt
	test ! -s $(BUILD_DIR)/asan_stderr.txt

clean:
	@bd="$(BUILD_DIR)"; \
	test -n "$${bd:?BUILD_DIR must be non-empty}" && test "$${bd}" != "/"; \
	rm -f "$${bd:?}/silqing_avx512_test" "$${bd:?}/silqing_avx512_asan" "$${bd:?}/asan_stderr.txt" \
	      "$${bd:?}/silqing_avx512.o" "$${bd:?}/libsilqing_avx512.so" \
	      "$${bd:?}/silqing_kernels_sm86.o" "$${bd:?}/silqing_bench_sm86.o" \
	      "$${bd:?}/silqing_bench_sm86" "$${bd:?}/libsilqing_s232.so" \
	      "$${bd:?}/ptxas_kernels.log" "$${bd:?}/ptxas_bench.log" "$${bd:?}/ptxas_shared.log" \
	      "$${bd:?}/silqing_kernels_sm86.sass" "$${bd:?}/silqing_bench_sm86.sass" "$${bd:?}/silqing_shared_sm86.sass" \
	      "$${bd:?}/s232_ref.npz" "$${bd:?}/s232_gpu_eval.json" "$${bd:?}/s232_gpu_partial.json" "$${bd:?}/partial_metrics.json"; \
	rm -rf __pycache__; \
	if [ -d "$${bd:?}" ]; then rmdir "$${bd:?}" 2>/dev/null || true; fi
