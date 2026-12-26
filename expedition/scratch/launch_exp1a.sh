#!/usr/bin/env bash
set -euo pipefail
mkdir -p /tmp/exp1a_src /tmp/exp1a_out /tmp/hf_cache /mnt/lpi69_tubeguard/exp1a_receipts
cp /mnt/lpi61b_siligoedel_v32b/siligoedel_v32b_core.py /tmp/exp1a_src/
cp /mnt/lpi69_tubeguard/run_exp1a_siligoedel_tubeguard.py /tmp/exp1a_src/
pip install --no-cache-dir -q --ignore-installed "Brotli>=1.2.0"
pip install --no-cache-dir -q "safetensors>=0.4.5" "tokenizers>=0.20" "huggingface_hub>=0.28" "pyarrow>=17.0" "nvidia-ml-py"
echo "=== EXP 1A CPU SELFTEST ==="
CUDA_VISIBLE_DEVICES="" python3 -I -B /tmp/exp1a_src/run_exp1a_siligoedel_tubeguard.py --cpu-selftest
echo "=== EXP 1A CUDA FULL RUN ==="
python3 -I -B /tmp/exp1a_src/run_exp1a_siligoedel_tubeguard.py \
  --core-dir /tmp/exp1a_src \
  --cal-train-file /mnt/lpi61b_siligoedel_v31/data_pkg/cal_train_128.jsonl \
  --test-ppl-file /mnt/lpi61b_siligoedel_v31/data_pkg/test_ppl_96.jsonl \
  --test-eval-file /mnt/lpi61b_siligoedel_v31/data_pkg/test_eval_80.jsonl \
  --out-dir /tmp/exp1a_out \
  --bucket-dir /mnt/lpi69_tubeguard/exp1a_receipts \
  --device cuda
cp -fv /tmp/exp1a_out/* /mnt/lpi69_tubeguard/exp1a_receipts/ || true
sync
ls -la /mnt/lpi69_tubeguard/exp1a_receipts/
