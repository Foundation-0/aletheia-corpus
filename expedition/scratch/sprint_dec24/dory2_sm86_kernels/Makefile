# Copyright 2026 Clean-Room Inference Authors
# SPDX-License-Identifier: Apache-2.0

NVCC ?= /opt/cuda/bin/nvcc
CC ?= gcc
PY ?= $(HOME)/.venvs/aletheia-gpu/bin/python3
GUARD ?= $(HOME)/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
HEADERS ?= ../dory2_raw/header_model-00001-of-00002.safetensors.json ../dory2_raw/header_model-00002-of-00002.safetensors.json

.PHONY: all build test-asan test-cpu test-gpu clean

all: build

libdory2_w4a16_sm86.so: dory2_w4a16_gemv_sm86.cu
	$(NVCC) -O3 -arch=sm_86 --shared -Xcompiler -fPIC -Xptxas -v $< -o $@ 2> ptxas_sm86.log

libsuffix_draft.so: suffix_draft.c
	$(CC) -O3 -march=native -Wall -Wextra -Werror -std=c11 -shared -fPIC $< -lm -o $@

build: libdory2_w4a16_sm86.so libsuffix_draft.so

test-asan: suffix_draft.c test_suffix_draft_asan.c
	$(CC) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -Wall -Wextra -Werror -std=c11 $^ -lm -o test_suffix_draft_asan
	./test_suffix_draft_asan
	rm -f test_suffix_draft_asan

test-cpu: build test-asan
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -B verify_cpu_r4.py --headers $(HEADERS) --out-r4 CPU_R4_RESULTS.json --out-bench CPU_LATENCY_BENCH.json
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -O -B verify_cpu_r4.py --headers $(HEADERS) --out-r4 /tmp/dory2_cpu_r4_opt.json
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -B -W error verify_cpu_r4.py --headers $(HEADERS) --out-r4 /tmp/dory2_cpu_r4_warn.json
	cmp CPU_R4_RESULTS.json /tmp/dory2_cpu_r4_opt.json && cmp CPU_R4_RESULTS.json /tmp/dory2_cpu_r4_warn.json
	rm -f /tmp/dory2_cpu_r4_opt.json /tmp/dory2_cpu_r4_warn.json

test-gpu: build
	TRITON_DEFAULT_FP_FUSION=1 python3 -I -B $(GUARD) --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 180 -- $(PY) -I -B bench_gpu_sm86.py --out GPU_SM86_BENCH.json

clean:
	rm -f libdory2_w4a16_sm86.so libsuffix_draft.so test_suffix_draft_asan ptxas_sm86.log
	find . -name "__pycache__" -type d -exec rm -rf {} +
