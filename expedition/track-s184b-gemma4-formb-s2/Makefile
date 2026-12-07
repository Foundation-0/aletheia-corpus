NVCC ?= nvcc
BUILD_DIR ?= $(HOME)/.cache/s184b_build
CUDA_FLAGS := -arch=sm_86 -O3 -std=c++20 --ptxas-options=-v --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror,-O3
BIN := $(BUILD_DIR)/siligemma_bench_sm86
SASS := $(BUILD_DIR)/siligemma_bench_sm86.sass

.PHONY: all build sass clean

all: build sass

$(BUILD_DIR):
	@mkdir -p $(BUILD_DIR)

$(BIN): siligemma_bench_sm86.cu siligemma_kernels_sm86.cu siligemma_arena.hpp | $(BUILD_DIR)
	$(NVCC) $(CUDA_FLAGS) siligemma_bench_sm86.cu -o $(BIN)

build: $(BIN)

sass: $(BIN)
	cuobjdump --dump-sass $(BIN) > $(SASS)
	@echo "LDL/STL count:"
	@grep -cE "\b(LDL|STL)(\.[A-Z0-9]+)?\b" $(SASS) || true

clean:
	rm -f "$(BIN)" "$(SASS)" && rmdir "$(BUILD_DIR)" 2>/dev/null || true
