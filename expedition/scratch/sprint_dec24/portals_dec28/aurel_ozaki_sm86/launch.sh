#!/bin/bash
set -eu
while pgrep -f '^bash queue.sh compile.log' >/dev/null; do sleep 2; done
bash queue.sh build.log bash build.sh
bash queue.sh bench.log deliverable/bench.py
bash queue.sh transfer.log deliverable/transfer.py ../../gpu_strike3_fast_lut4_v2_and_real_llm/deliverable "$HOME"/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/*
