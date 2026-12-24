#!/usr/bin/env bash
set -euo pipefail

echo "[launch_v33] Installing lightweight runtime deps (safetensors, tokenizers, huggingface_hub, pyarrow, nvidia-ml-py) ..."
python3 -m pip install -q --no-cache-dir \
  "safetensors>=0.4.5" \
  "tokenizers>=0.20.0" \
  "huggingface_hub>=0.26.0" \
  "pyarrow>=17.0.0" \
  "nvidia-ml-py>=12.535.0"

echo "[launch_v33] Copying scripts locally and running fast CPU selftest check ..."
mkdir -p /tmp/v33_src /tmp/v33_out /tmp/v33_work /mnt/lpi61b_siligoedel_v33/receipts
cp /mnt/lpi61b_siligoedel_v33/siligoedel_v32b_core.py /tmp/v33_src/
cp /mnt/lpi61b_siligoedel_v33/siligoedel_v33_core.py /tmp/v33_src/
cp /mnt/lpi61b_siligoedel_v33/run_v33_cloud_experiment.py /tmp/v33_src/
cp /mnt/lpi61b_siligoedel_v33/PREREG_SILIGOEDEL_V33.json /mnt/lpi61b_siligoedel_v33/receipts/

PYTHONDONTWRITEBYTECODE=1 python3 -B /tmp/v33_src/run_v33_cloud_experiment.py --cpu-selftest

echo "[launch_v33] Launching full 4-arm SiliGoedel-V3.3 cloud experiment on A100 ..."
PYTHONDONTWRITEBYTECODE=1 python3 -B /tmp/v33_src/run_v33_cloud_experiment.py \
  --cal-train-file /mnt/lpi61b_siligoedel_v31/data_pkg/cal_train_128.jsonl \
  --test-ppl-file /mnt/lpi61b_siligoedel_v31/data_pkg/test_ppl_96.jsonl \
  --test-eval-file /mnt/lpi61b_siligoedel_v31/data_pkg/test_eval_80.jsonl \
  --out-dir /tmp/v33_out \
  --work-dir /tmp/v33_work \
  --bucket-checkpoint-dir /mnt/lpi61b_siligoedel_v33/receipts \
  --staging-repo ahrazzle/siligoedel-v3-3-staging \
  --device cuda \
  --epochs 2 \
  --train-bs 2 \
  --grad-accum 2 \
  --lr-ac 5e-5 \
  --lr-dc 2.5e-5 \
  --ce-weight 0.25 \
  --hard-replay-weight 1.35 \
  --max-train-seconds 1200 \
  --k-eval 4 \
  --max-new-tokens 384 \
  --eval-bs 40 \
  --prefill-chunk-bs 16 \
  --max-wall-mins 135.0 \
  --seed 42
