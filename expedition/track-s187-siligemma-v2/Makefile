NVCC ?= nvcc
CXX ?= g++
BUILD_DIR ?= /tmp/s187_build
BENCH_BIN := $(BUILD_DIR)/siligemma_v2_bench
KERNEL_SO := $(BUILD_DIR)/libsiligemma_v2_kernels.so
CPU_TEST_BIN := $(BUILD_DIR)/siligemma_v2_cpu_test
HOST_WARN_FLAGS := -Wall -Wextra -Werror
NVCC_WARN_FLAGS := --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror

CXXFLAGS := -O3 -std=c++20 $(HOST_WARN_FLAGS)
NVCCFLAGS := -O3 -std=c++20 -arch=sm_86 $(NVCC_WARN_FLAGS) -Xptxas -v -ldl -lpthread
SO_NVCCFLAGS := -O3 -std=c++20 -arch=sm_86 -shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror --Werror all-warnings -Xptxas -v -DSILIGEMMA_BUILD_SHARED_SO

.PHONY: all cpu kernel-so test-cpu bench-build audit-sass clean

all: bench-build kernel-so

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

bench-build: $(BUILD_DIR) siligemma_v2_arena.hpp siligemma_v2_kernels_sm86.cu siligemma_v2_bench_sm86.cu
	$(NVCC) $(NVCCFLAGS) siligemma_v2_bench_sm86.cu -o $(BENCH_BIN)

kernel-so: $(BUILD_DIR) siligemma_v2_arena.hpp siligemma_v2_kernels_sm86.cu
	$(NVCC) $(SO_NVCCFLAGS) siligemma_v2_kernels_sm86.cu -o $(KERNEL_SO)

cpu: $(BUILD_DIR) siligemma_v2_arena.hpp
	printf '#include "siligemma_v2_arena.hpp"\nint main() { return 0; }\n' | $(CXX) $(CXXFLAGS) -I. -x c++ - -o $(CPU_TEST_BIN)

test-cpu: cpu bench-build
	timeout -k 5 60 $(CPU_TEST_BIN)
	timeout -k 5 60 $(BENCH_BIN) --cpu-selftest

audit-sass: bench-build kernel-so
	@echo "=== Checking sm_86 register cap (<=48), 0 stack, 0 spill, 0 LDL/STL ==="
	@cuobjdump -res-usage $(BENCH_BIN) > $(BUILD_DIR)/res_usage.txt
	@cuobjdump -sass $(BENCH_BIN) > $(BUILD_DIR)/sass.txt
	@cuobjdump -res-usage $(KERNEL_SO) > $(BUILD_DIR)/so_res_usage.txt
	@cuobjdump -sass $(KERNEL_SO) > $(BUILD_DIR)/so_sass.txt
	@printf '%s\n' \
	  'import pathlib, re, sys' \
	  'checks = [("bench", "$(BUILD_DIR)/res_usage.txt", "$(BUILD_DIR)/sass.txt"), ("so", "$(BUILD_DIR)/so_res_usage.txt", "$(BUILD_DIR)/so_sass.txt")]' \
	  'ok = True' \
	  'for label, ru_p, sa_p in checks:' \
	  '    txt = pathlib.Path(ru_p).read_text()' \
	  '    regs = [int(m.group(1)) for m in re.finditer(r"REG:(\d+)", txt)]' \
	  '    stacks = [int(m.group(1)) for m in re.finditer(r"STACK:(\d+)", txt)]' \
	  '    locs = [int(m.group(1)) for m in re.finditer(r"LOCAL:(\d+)", txt)]' \
	  '    sass = pathlib.Path(sa_p).read_text()' \
	  '    ldl = len(re.findall(r"\b(?:LDL|STL)\b", sass))' \
	  '    print(f"{label}: kernels={len(regs)} max_reg={max(regs) if regs else -1} max_stack={max(stacks) if stacks else -1} max_local={max(locs) if locs else -1} ldl_stl={ldl}")' \
	  '    ok = ok and bool(regs) and max(regs) <= 48 and max(stacks) == 0 and max(locs) == 0 and ldl == 0' \
	  'sys.exit(0 if ok else 1)' | python3 -I -B -

clean:
	rm -f $(BENCH_BIN) $(KERNEL_SO) $(CPU_TEST_BIN) $(BUILD_DIR)/res_usage.txt $(BUILD_DIR)/sass.txt $(BUILD_DIR)/so_res_usage.txt $(BUILD_DIR)/so_sass.txt
	@if [ -d "$(BUILD_DIR)" ]; then rmdir "$(BUILD_DIR)" 2>/dev/null || true; fi
