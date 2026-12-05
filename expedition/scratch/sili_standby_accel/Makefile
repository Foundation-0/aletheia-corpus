# SPDX-License-Identifier: Apache-2.0
CC ?= gcc
NVCC ?= $(shell command -v nvcc 2>/dev/null)
CUDA_ARCH ?= sm_86

CFLAGS_BASE := -std=c11 -Wall -Wextra -Werror -fPIC
CFLAGS_OPT  := $(CFLAGS_BASE) -O3 -march=native -fopenmp
CFLAGS_SAN  := $(CFLAGS_BASE) -O1 -g -march=native -fsanitize=address,undefined -fno-sanitize-recover=all

BUILD_DIR := build
DET_SO    := $(BUILD_DIR)/libdetreduce127.so
BRAID_SO  := $(BUILD_DIR)/libbraid_hypergraph.so

.PHONY: all libs test-san sass-audit clean

all: libs

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

ifeq ($(strip $(NVCC)),)
libs: $(BUILD_DIR)
	$(CC) $(CFLAGS_OPT) -shared detreduce127.c -o $(DET_SO) -lm
	$(CC) $(CFLAGS_OPT) -shared braid_hypergraph.c -o $(BRAID_SO) -lgomp
else
libs: $(BUILD_DIR)
	$(CC) $(CFLAGS_OPT) -DDET127_ENABLE_CUDA -c detreduce127.c -o $(BUILD_DIR)/detreduce127.o
	$(NVCC) -O3 -arch=$(CUDA_ARCH) -maxrregcount=48 -Xcompiler "-fPIC -Wall" -Xptxas -v -c detreduce127.cu -o $(BUILD_DIR)/detreduce127_cu.o
	$(NVCC) -shared -arch=$(CUDA_ARCH) -Xcompiler "-fPIC -fopenmp" $(BUILD_DIR)/detreduce127.o $(BUILD_DIR)/detreduce127_cu.o -o $(DET_SO) -lm -lgomp
	$(CC) $(CFLAGS_OPT) -DBRAID_ENABLE_CUDA -c braid_hypergraph.c -o $(BUILD_DIR)/braid_hypergraph.o
	$(NVCC) -O3 -arch=$(CUDA_ARCH) -maxrregcount=48 -Xcompiler "-fPIC -Wall" -Xptxas -v -c braid_hypergraph.cu -o $(BUILD_DIR)/braid_hypergraph_cu.o
	$(NVCC) -shared -arch=$(CUDA_ARCH) -Xcompiler "-fPIC -fopenmp" $(BUILD_DIR)/braid_hypergraph.o $(BUILD_DIR)/braid_hypergraph_cu.o -o $(BRAID_SO) -lgomp
endif

test-san: $(BUILD_DIR)
	$(CC) $(CFLAGS_SAN) detreduce127.c test_detreduce127.c -o $(BUILD_DIR)/test_detreduce127_san -lm
	$(CC) $(CFLAGS_SAN) braid_hypergraph.c test_braid_hypergraph.c -o $(BUILD_DIR)/test_braid_san
	UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 ASAN_OPTIONS=detect_leaks=1:halt_on_error=1:abort_on_error=1 ./$(BUILD_DIR)/test_detreduce127_san
	UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 ASAN_OPTIONS=detect_leaks=1:halt_on_error=1:abort_on_error=1 ./$(BUILD_DIR)/test_braid_san

sass-audit: libs
ifeq ($(strip $(NVCC)),)
	@echo "ERROR: nvcc not found; cannot run $(CUDA_ARCH) SASS audit" >&2
	@exit 1
else
	@command -v cuobjdump >/dev/null 2>&1 || { echo "ERROR: cuobjdump not found" >&2; exit 1; }
	@for obj in $(BUILD_DIR)/detreduce127_cu.o $(BUILD_DIR)/braid_hypergraph_cu.o; do \
		cuobjdump --dump-sass $$obj > $(BUILD_DIR)/sass_tmp.txt || { rm -f $(BUILD_DIR)/sass_tmp.txt; exit 1; }; \
		if grep -qE '^[[:space:]]*/\*.*\*/[[:space:]]+(@!?U?P([0-9]+|T)[[:space:]]+)?(LDL|STL)([^[:alnum:]_]|$$)' $(BUILD_DIR)/sass_tmp.txt; then \
			echo "FAIL: LDL/STL local-memory spill in $$obj" >&2; \
			rm -f $(BUILD_DIR)/sass_tmp.txt; \
			exit 1; \
		fi; \
		rm -f $(BUILD_DIR)/sass_tmp.txt; \
		echo "PASS: $$obj LDL=0 / STL=0 on $(CUDA_ARCH)"; \
	done
endif

clean:
	rm -rf ./build
