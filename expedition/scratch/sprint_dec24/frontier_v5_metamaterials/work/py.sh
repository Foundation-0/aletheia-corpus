#!/bin/bash
CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 timeout ${T:-100} nice [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -B "$@"
