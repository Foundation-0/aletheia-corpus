#!/usr/bin/env bash
set -euo pipefail
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
mkdir -p /tmp/exp1b_src /tmp/exp1b_out /tmp/hf_cache /mnt/lpi69_tubeguard/exp1b_receipts
cp /mnt/lpi69_tubeguard/run_exp1b_qwen4_moe_router_cliff.py /tmp/exp1b_src/
pip install --no-cache-dir -q --ignore-installed "Brotli>=1.2.0"
pip install --no-cache-dir -q "jinja2>=3.1.6" "transformers==5.27.1" "accelerate==1.16.0" tiktoken xgrammar pillow scipy pyarrow datasets nvidia-ml-py "huggingface_hub>=0.30.0" "safetensors>=0.4.3"
echo "=== EXP 1B CPU SELFTEST ==="
CUDA_VISIBLE_DEVICES="" python3 -I -B /tmp/exp1b_src/run_exp1b_qwen4_moe_router_cliff.py --cpu-selftest
echo "=== EXP 1B CUDA FULL RUN ==="
python3 -I -B /tmp/exp1b_src/run_exp1b_qwen4_moe_router_cliff.py \
  --model-id Qwen/Qwen4-35B-A3B \
  --test-eval-file /mnt/lpi61b_siligoedel_v31/data_pkg/test_eval_80.jsonl \
  --test-ppl-file /mnt/lpi61b_siligoedel_v31/data_pkg/test_ppl_96.jsonl \
  --out-dir /tmp/exp1b_out \
  --bucket-dir /mnt/lpi69_tubeguard/exp1b_receipts \
  --device cuda
cp -fv /tmp/exp1b_out/* /mnt/lpi69_tubeguard/exp1b_receipts/ || true
sync
ls -la /mnt/lpi69_tubeguard/exp1b_receipts/
