#!/usr/bin/env bash
# pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime
set -euo pipefail
export HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1 OMP_NUM_THREADS=2
if ! python3 -I -B -c 'import pynvml' 2>/dev/null; then
    python3 -I -B -m pip install --quiet --disable-pip-version-check --no-deps nvidia-ml-py
fi
cd /mnt/lpi328c_s1/in
sha256sum -c manifest_c.sha256
python3 -I -B /mnt/lpi328c_s1/in/train_eval_hermitian_weft_s1.py \
  --manifest /mnt/lpi328c_s1/in/manifest_c.json --wiki /mnt/lpi328c_s1/in/wiki.train.raw \
  --out-dir /mnt/lpi328c_s1/out
python3 -I -B - <<'PY'
import pynvml as nv
import time
nv.nvmlInit()
gpu = nv.nvmlDeviceGetHandleByIndex(0)
for _ in range(50):
    mem = nv.nvmlDeviceGetMemoryInfo(gpu, version=nv.nvmlMemory_v2)
    used = max(0, mem.used - mem.reserved)
    if used < 50 * 2**20:
        break
    time.sleep(.1)
nv.nvmlShutdown()
print("post_exit_bytes", used)
if used >= 50 * 2**20:
    raise SystemExit("post-exit memory limit")
PY
