SHELL       := /bin/bash
.SHELLFLAGS := -euo pipefail -c
CXX         ?= g++
NVCC        ?= $(shell command -v nvcc 2>/dev/null || echo /opt/cuda/bin/nvcc)
ARCH        ?= sm_86
CACHE_ROOT  ?= $(if $(XDG_CACHE_HOME),$(XDG_CACHE_HOME),$(HOME)/.cache)
BUILD_DIR   := $(CACHE_ROOT)/siliqwen_v3_build

BENCH_BIN   := $(BUILD_DIR)/s234_qwen2_bench_sm86
KERNEL_OBJ  := $(BUILD_DIR)/s234_qwen2_kernels_sm86.o
KERNEL_SO   := $(BUILD_DIR)/libs234_qwen2_kernels.so
CPU_TEST    := $(BUILD_DIR)/cpu_arena_ref

CXXFLAGS    := -O3 -std=c++17 -Wall -Wextra -Werror
SANFLAGS    := -O1 -g -std=c++17 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all
NVCCFLAGS   := -arch=$(ARCH) -O3 -std=c++17 --ptxas-options=-v --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror -ldl -lpthread
OBJ_FLAGS   := -arch=$(ARCH) -O3 -std=c++17 --ptxas-options=-v --Werror all-warnings -Xcompiler -fPIC,-Wall,-Wextra,-Werror -DSILIQWEN3_BUILD_OBJ -c
SO_NVCCFLAGS:= -arch=$(ARCH) -O3 -std=c++17 --ptxas-options=-v --Werror all-warnings -shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror -DSILIQWEN3_BUILD_SHARED_SO

.PHONY: all compile-cuda kernel-obj kernel-so audit-sass test-cpu clean

all: audit-sass test-cpu

$(BUILD_DIR):
	@mkdir -p "$(BUILD_DIR)"

compile-cuda: $(BENCH_BIN)

$(BENCH_BIN): s234_qwen2_bench_sm86.cu s234_qwen2_kernels_sm86.cu s234_qwen2_arena.hpp | $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(NVCCFLAGS) -I. s234_qwen2_bench_sm86.cu -o $@ 2>&1 | tee "$(BUILD_DIR)/ptxas_bench.log"

kernel-obj: $(KERNEL_OBJ)

$(KERNEL_OBJ): s234_qwen2_kernels_sm86.cu s234_qwen2_arena.hpp | $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(OBJ_FLAGS) -I. s234_qwen2_kernels_sm86.cu -o $@ 2>&1 | tee "$(BUILD_DIR)/ptxas_obj.log"

kernel-so: $(KERNEL_SO)

$(KERNEL_SO): s234_qwen2_kernels_sm86.cu s234_qwen2_arena.hpp | $(BUILD_DIR)
	CUDA_VISIBLE_DEVICES="" $(NVCC) $(SO_NVCCFLAGS) -I. s234_qwen2_kernels_sm86.cu -o $@ 2>&1 | tee "$(BUILD_DIR)/ptxas_so.log"

audit-sass: compile-cuda kernel-obj kernel-so
	cuobjdump --dump-sass "$(BENCH_BIN)" > "$(BUILD_DIR)/bench.sass"
	cuobjdump -res-usage "$(BENCH_BIN)" > "$(BUILD_DIR)/bench_res.txt"
	cuobjdump --dump-sass "$(KERNEL_OBJ)" > "$(BUILD_DIR)/obj.sass"
	cuobjdump -res-usage "$(KERNEL_OBJ)" > "$(BUILD_DIR)/obj_res.txt"
	cuobjdump --dump-sass "$(KERNEL_SO)" > "$(BUILD_DIR)/so.sass"
	cuobjdump -res-usage "$(KERNEL_SO)" > "$(BUILD_DIR)/so_res.txt"
	@printf '%s\n' \
	  'import json, pathlib, re, sys' \
	  'targets = [' \
	  '  ("bench", "$(BUILD_DIR)/ptxas_bench.log", "$(BUILD_DIR)/bench_res.txt", "$(BUILD_DIR)/bench.sass"),' \
	  '  ("obj",   "$(BUILD_DIR)/ptxas_obj.log",   "$(BUILD_DIR)/obj_res.txt",   "$(BUILD_DIR)/obj.sass"),' \
	  '  ("so",    "$(BUILD_DIR)/ptxas_so.log",    "$(BUILD_DIR)/so_res.txt",    "$(BUILD_DIR)/so.sass"),' \
	  ']' \
	  'ok = True' \
	  'summary = {}' \
	  'for label, ptx_p, res_p, sa_p in targets:' \
	  '    ptx = pathlib.Path(ptx_p).read_text(encoding="utf-8")' \
	  '    p_regs = [int(m.group(1)) for m in re.finditer(r"Used\s+(\d+)\s+registers", ptx)]' \
	  '    p_st = [m for m in re.finditer(r"(\d+)\s+bytes stack frame,\s*(\d+)\s+bytes spill stores,\s*(\d+)\s+bytes spill loads", ptx)]' \
	  '    res = pathlib.Path(res_p).read_text(encoding="utf-8")' \
	  '    r_regs = [int(m.group(1)) for m in re.finditer(r"REG:(\d+)", res)]' \
	  '    r_st = [int(m.group(1)) for m in re.finditer(r"STACK:(\d+)", res)]' \
	  '    r_loc = [int(m.group(1)) for m in re.finditer(r"LOCAL:(\d+)", res)]' \
	  '    sass = pathlib.Path(sa_p).read_text(encoding="utf-8")' \
	  '    ldl = len(re.findall(r"\b(?:LDL|STL)(?:\.[A-Z0-9]+)?\b", sass))' \
	  '    ptx_ok = bool(p_regs) and len(p_st) == len(p_regs) and max(p_regs, default=999) <= 48 and all(int(m.group(i)) == 0 for m in p_st for i in (1, 2, 3))' \
	  '    res_ok = bool(r_regs) and len(r_st) == len(r_regs) and len(r_loc) == len(r_regs) and max(r_regs, default=999) <= 48 and max(r_st, default=-1) == 0 and max(r_loc, default=-1) == 0' \
	  '    t_ok = ptx_ok and res_ok and ldl == 0' \
	  '    summary[label] = {"ptx_entries": len(p_regs), "cuobj_entries": len(r_regs), "ptx_max_reg": max(p_regs, default=-1), "cuobj_max_reg": max(r_regs, default=-1), "max_stack_bytes": max(r_st, default=-1), "max_local_bytes": max(r_loc, default=-1), "max_spill_bytes": max([max(int(m.group(2)), int(m.group(3))) for m in p_st], default=-1), "ldl_stl": ldl, "pass": t_ok}' \
	  '    print(f"SASS_TARGET {label}: ptx_entries={len(p_regs)} cuobj_entries={len(r_regs)} ptx_max_reg={max(p_regs, default=-1)} cuobj_max_reg={max(r_regs, default=-1)} max_stack={max(r_st, default=-1)} max_local={max(r_loc, default=-1)} ldl_stl={ldl} ok={t_ok}")' \
	  '    ok = ok and t_ok' \
	  'pathlib.Path("$(BUILD_DIR)/sass_audit.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")' \
	  'sys.exit(0 if ok else 1)' | python3 -I -B -
	@echo "ZERO_SPILL_SASS_AUDIT_PASS=1"

test-cpu: $(BUILD_DIR) $(BENCH_BIN)
	printf '#include "s234_qwen2_arena.hpp"\nint main() { return s234::run_arena_cpu_selftest(); }\n' | CUDA_VISIBLE_DEVICES="" $(CXX) $(SANFLAGS) -I. -x c++ - -lm -ldl -lpthread -o "$(CPU_TEST)"
	ASAN_OPTIONS=detect_leaks=1:halt_on_error=1:abort_on_error=1 UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 CUDA_VISIBLE_DEVICES="" "$(CPU_TEST)" 2> "$(BUILD_DIR)/cpu_test.stderr"
	@test ! -s "$(BUILD_DIR)/cpu_test.stderr"
	CUDA_VISIBLE_DEVICES="" "$(BENCH_BIN)" --cpu-selftest

clean:
	@test -n "$(BUILD_DIR)"
	BUILD_DIR="$(BUILD_DIR)" && rm -f \
	  "$${BUILD_DIR:?}/cpu_arena_ref" \
	  "$${BUILD_DIR:?}/cpu_test.stderr" \
	  "$${BUILD_DIR:?}/s234_qwen2_bench_sm86" \
	  "$${BUILD_DIR:?}/s234_qwen2_kernels_sm86.o" \
	  "$${BUILD_DIR:?}/libs234_qwen2_kernels.so" \
	  "$${BUILD_DIR:?}/ptxas_bench.log" "$${BUILD_DIR:?}/ptxas_obj.log" "$${BUILD_DIR:?}/ptxas_so.log" \
	  "$${BUILD_DIR:?}/bench.sass" "$${BUILD_DIR:?}/obj.sass" "$${BUILD_DIR:?}/so.sass" \
	  "$${BUILD_DIR:?}/bench_res.txt" "$${BUILD_DIR:?}/obj_res.txt" "$${BUILD_DIR:?}/so_res.txt" \
	  "$${BUILD_DIR:?}/sass_audit.json"
	@if [ -d "$(BUILD_DIR)" ]; then rmdir --ignore-fail-on-non-empty "$(BUILD_DIR)"; fi
