set -euo pipefail
test -f checks_gpu/guard.exit
date -u -Ins
env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B - <<'PY'
import torch
if not torch.cuda.is_available(): raise RuntimeError("CUDA unavailable")
allocated = torch.cuda.memory_allocated()
print('torch.cuda.memory_allocated() =',allocated)
if allocated: raise RuntimeError('nonzero allocation')
PY
nvidia-smi
nvidia-smi --query-compute-apps=pid,process_name,used_gpu_memory --format=csv,noheader,nounits >checks_gpu/compute_processes.csv
test ! -s checks_gpu/compute_processes.csv
echo 'compute processes = 0'
nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader,nounits | tee checks_gpu/gpu_final.csv | awk -F', ' '$1 !~ /^[0-9]+$/ || $1>=50 || $2!="0" {exit 1} END {if(NR!=1) exit 1}'
date -u -Ins
