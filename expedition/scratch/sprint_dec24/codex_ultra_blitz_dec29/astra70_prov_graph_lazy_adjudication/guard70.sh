#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=2 RAYON_NUM_THREADS=4
export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export NVIDIA_TF32_OVERRIDE=0 PYTHONUNBUFFERED=1 HF_HUB_DISABLE_PROGRESS_BARS=1
export TMPDIR="$PWD/.cache/tmp" CUDA_CACHE_PATH="$PWD/.cache/cuda" TRITON_CACHE_DIR="$PWD/.cache/triton" TORCHINDUCTOR_CACHE_DIR="$PWD/.cache/torch"
mkdir -p "$TMPDIR"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
guard="$HOME/Projects/expedition/scripts/host_resource_guard.py"
sha256sum -c PREREGISTRATION.sha256
test ! -e TEST_OPEN.json
rc=0
{ time python3 -I -B "$guard" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3600 -- "$py" -I -B worker70.py; } 2>&1 | tee WORKER.log || rc=$?
for i in {1..60}; do
    used=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
    if ((used<50)); then break; fi
    sleep 0.25
done
if test -f WORKER.json; then
"$py" -I -B - "$rc" "$used" <<'PY'
import sys,os,time
sys.path.insert(0,os.getcwd())
from fixtures70 import *
v=load('WORKER.json')
v.update(exit_code=int(sys.argv[1]),post_mib=int(sys.argv[2]),post_ns=time.time_ns(),WEIGHTS=no_weights())
save('GPU_TEARDOWN.json',v)
need(v['post_mib']<50 and not (v['allocated_bytes'] or v['reserved_bytes'] or v['WEIGHTS']),'cleanup')
PY
fi
exit "$rc"
