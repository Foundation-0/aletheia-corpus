# SPDX-License-Identifier: Apache-2.0
# Track S238 (EXP-S238-TBE-BF16X): GeoRefine TBE x TensorFold 12-bit bf16x on sm_86
# Builds strictly into /tmp/s238_build/ so source tree stays 0-ELF, 0-weights, 0-__pycache__.

SHELL := /bin/bash
CXX ?= g++
NVCC ?= nvcc
CUOBJDUMP ?= cuobjdump
CUDA_ARCH ?= -arch=sm_86
HOST_WARN := -Wall,-Wextra,-Werror
BUILD_DIR := /tmp/s238_build

CXXFLAGS := -O3 -std=c++17 -Wall -Wextra -Werror -pthread
ASAN_CXXFLAGS := -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -std=c++17 -Wall -Wextra -Werror -pthread
NVCC_FLAGS := $(CUDA_ARCH) -O3 -std=c++17 --maxrregcount=48 --ptxas-options=-v --Werror all-warnings -Xcompiler $(HOST_WARN)

.PHONY: all compile-cpu compile-cuda compile-shared audit-sass test-cpu test-asan clean

all: compile-cpu compile-cuda compile-shared audit-sass test-cpu test-asan

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

compile-cpu: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(CXX) $(CXXFLAGS) s238_cpu_test.cpp s238_codec_lib.cpp -lm -o $(BUILD_DIR)/s238_cpu_test

compile-cuda: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCC_FLAGS) -c s238_bf16x_sm86.cu -o $(BUILD_DIR)/s238_bf16x_sm86.o 2> $(BUILD_DIR)/ptxas_kernels.log
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(CUDA_ARCH) -O3 -std=c++17 -Xcompiler $(HOST_WARN),-pthread $(BUILD_DIR)/s238_bf16x_sm86.o -lm -ldl -lpthread -o $(BUILD_DIR)/s238_bench_sm86

compile-shared: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(CXX) $(CXXFLAGS) -fPIC -shared s238_codec_lib.cpp -o $(BUILD_DIR)/libs238_codec.so

audit-sass: compile-cuda
	CUDA_VISIBLE_DEVICES="" $(CUOBJDUMP) --dump-sass $(BUILD_DIR)/s238_bf16x_sm86.o > $(BUILD_DIR)/s238_bf16x_sm86.sass
	@ldl_k=$$(grep -cE '\bLDL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/s238_bf16x_sm86.sass || true); \
	stl_k=$$(grep -cE '\bSTL(\.[A-Z0-9]+)?\b' $(BUILD_DIR)/s238_bf16x_sm86.sass || true); \
	echo "SASS_AUDIT: KERNELS(LDL=$${ldl_k},STL=$${stl_k})"; \
	test "$${ldl_k}" = "0" && test "$${stl_k}" = "0"

test-cpu: compile-cpu compile-shared
	CUDA_VISIBLE_DEVICES="" $(BUILD_DIR)/s238_cpu_test --self-test

test-asan: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(CXX) $(ASAN_CXXFLAGS) s238_cpu_test.cpp s238_codec_lib.cpp -lm -o $(BUILD_DIR)/s238_cpu_asan
	CUDA_VISIBLE_DEVICES="" ASAN_OPTIONS=detect_leaks=1:halt_on_error=1:abort_on_error=1 UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 $(BUILD_DIR)/s238_cpu_asan --self-test 2> $(BUILD_DIR)/asan_stderr.txt
	test ! -s $(BUILD_DIR)/asan_stderr.txt

clean:
	@bd="$(BUILD_DIR)"; \
	test -n "$${bd:?BUILD_DIR must be non-empty}" && test "$${bd}" != "/"; \
	rm -f "$${bd:?}/s238_cpu_test" "$${bd:?}/s238_cpu_asan" "$${bd:?}/asan_stderr.txt" \
	      "$${bd:?}/libs238_codec.so" "$${bd:?}/s238_bf16x_sm86.o" \
	      "$${bd:?}/s238_bench_sm86" "$${bd:?}/ptxas_kernels.log" \
	      "$${bd:?}/s238_bf16x_sm86.sass" "$${bd:?}/s238_gpu_bench.json"; \
	rm -rf __pycache__; \
	if [ -d "$${bd:?}" ]; then rmdir "$${bd:?}" 2>/dev/null || true; fi
