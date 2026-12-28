#!/bin/bash
set -eu
while pgrep -f '^bash launch.sh' >/dev/null; do sleep 1; done
nvidia-smi --query-gpu=memory.used,memory.reserved --format=csv > idle-build.txt
ls build/dory.so
bash queue.sh bench.log deliverable/bench.py
bash queue.sh transfer.log deliverable/transfer.py ../../gpu_strike3_fast_lut4_v2_and_real_llm/deliverable "$HOME"/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/*
bash rundory.sh
