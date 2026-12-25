# Copyright 2026 Clean-Room Inference Authors
# SPDX-License-Identifier: Apache-2.0

NVCC ?= /opt/cuda/bin/nvcc
CC ?= gcc
PY ?= $(HOME)/.venvs/aletheia-gpu/bin/python3
GUARD ?= $(HOME)/Projects/expedition/scripts/host_resource_guard.py
SAM_SRC ?= ../dory2_sm86_kernels/suffix_draft.c

.PHONY: all build test-cpu test-gpu-kernels test-gpu-e2e test-gpu-longctx clean

all: build

libdory2_mixed_sm86.so: dory2_mixed_sm86.cu
	$(NVCC) -O3 -arch=sm_86 --shared -Xcompiler -fPIC -Xptxas -v $< -o $@ 2> ptxas_mixed_sm86.log

libsuffix_draft.so: $(SAM_SRC)
	$(CC) -O3 -march=native -Wall -Wextra -Werror -std=c11 -shared -fPIC $< -lm -o $@

build: libdory2_mixed_sm86.so libsuffix_draft.so

test-cpu: build
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -B dory2_crystalspec_engine.py --cpu-selftest
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -O -B dory2_crystalspec_engine.py --cpu-selftest
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -B -W error dory2_crystalspec_engine.py --cpu-selftest
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -B dory2_longctx_diag.py --cpu-selftest
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -O -B dory2_longctx_diag.py --cpu-selftest
	CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $(PY) -I -B -W error dory2_longctx_diag.py --cpu-selftest

test-gpu-kernels: build
	systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 $(PY) -I -B $(GUARD) --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- $(PY) -I -B bench_kernels_sm86.py

test-gpu-e2e: build
	systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 TRITON_DEFAULT_FP_FUSION=1 $(PY) -I -B $(GUARD) --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- $(PY) -I -B dory2_crystalspec_engine.py --mode eager-only --max-new-tokens 64
	systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 $(PY) -I -B $(GUARD) --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- $(PY) -I -B dory2_crystalspec_engine.py --mode fused-only --max-new-tokens 64

test-gpu-longctx: build
	systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 $(PY) -I -B $(GUARD) --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1800 -- $(PY) -I -B dory2_longctx_diag.py

clean:
	rm -f libdory2_mixed_sm86.so libsuffix_draft.so ptxas_mixed_sm86.log
