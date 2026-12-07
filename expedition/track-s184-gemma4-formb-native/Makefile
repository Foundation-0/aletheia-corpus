CXX        ?= g++
NVCC       ?= /opt/cuda/bin/nvcc
ARCH       ?= sm_86
BUILD_DIR  := /tmp/s184_build

CXXFLAGS   := -O3 -std=c++20 -Wall -Wextra -Werror
NVCCFLAGS  := -arch=$(ARCH) -O3 -std=c++20 --ptxas-options=-v --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror

.PHONY: all compile-cuda audit-sass test-cpu clean

all: compile-cuda audit-sass

$(BUILD_DIR):
	@mkdir -p "$(BUILD_DIR)"

compile-cuda: $(BUILD_DIR)/siligemma_kernels_sm86.o $(BUILD_DIR)/siligemma_bench_sm86

$(BUILD_DIR)/siligemma_kernels_sm86.o: siligemma_kernels_sm86.cu siligemma_arena.hpp | $(BUILD_DIR)
	$(NVCC) $(NVCCFLAGS) -c siligemma_kernels_sm86.cu -o $@ 2>&1 | tee "$(BUILD_DIR)/ptxas_kernels.log"

$(BUILD_DIR)/siligemma_bench_sm86: siligemma_bench_sm86.cu siligemma_kernels_sm86.cu siligemma_arena.hpp | $(BUILD_DIR)
	$(NVCC) $(NVCCFLAGS) siligemma_bench_sm86.cu -o $@ 2>&1 | tee "$(BUILD_DIR)/ptxas_bench.log"

audit-sass: compile-cuda
	cuobjdump --dump-sass "$(BUILD_DIR)/siligemma_bench_sm86" > "$(BUILD_DIR)/bench.sass"
	@if grep -E '([1-9][0-9]* bytes stack frame|[1-9][0-9]* bytes spill stores|[1-9][0-9]* bytes spill loads)' "$(BUILD_DIR)/ptxas_bench.log" "$(BUILD_DIR)/ptxas_kernels.log"; then \
		echo "ERROR: non-zero stack or register spill detected" >&2; \
		exit 1; \
	fi
	@if grep -E '\b(LDL|STL)(\.[A-Z0-9]+)?\b' "$(BUILD_DIR)/bench.sass"; then \
		echo "ERROR: local memory instruction LDL/STL detected in SASS" >&2; \
		exit 1; \
	fi
	@echo "ZERO_SPILL_SASS_AUDIT_PASS=1"

test-cpu: $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" printf '#include "siligemma_arena.hpp"\nint main(){return 0;}\n' | $(CXX) $(CXXFLAGS) -I. -x c++ - -lm -o "$(BUILD_DIR)/cpu_arena_ref"
	CUDA_VISIBLE_DEVICES="" "$(BUILD_DIR)/cpu_arena_ref"
	CUDA_VISIBLE_DEVICES="" python3 -I -B test_s184_cpu.py

clean:
	rm -f "$(BUILD_DIR)/siligemma_kernels_sm86.o" "$(BUILD_DIR)/siligemma_bench_sm86" \
	      "$(BUILD_DIR)/ptxas_kernels.log" "$(BUILD_DIR)/ptxas_bench.log" \
	      "$(BUILD_DIR)/bench.sass" "$(BUILD_DIR)/cpu_arena_ref"
	@if [ -d "$(BUILD_DIR)" ]; then rmdir "$(BUILD_DIR)" 2>/dev/null || true; fi
