set -euo pipefail
C=checks_gpu_v1_1
P=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
test -f "$C/exit.txt"
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
CUDA_VISIBLE_DEVICES=0 "$P" -I -B - <<'PY' > "$C/torch_teardown.json"
import torch,json
if not torch.cuda.is_available(): raise RuntimeError('GPU unavailable')
allocated=torch.cuda.memory_allocated(0)
print(json.dumps(dict(allocated=allocated,gpu=torch.cuda.get_device_name(0))))
if allocated: raise RuntimeError('nonzero allocated')
PY
sleep 2
date -u -Ins
nvidia-smi
nvidia-smi --query-gpu=name,memory.used,utilization.gpu --format=csv,noheader,nounits > "$C/final_gpu.csv"
cat "$C/final_gpu.csv"
awk -F, 'NR!=1 || $2+0>=50 || $3+0!=0 {exit 1} END{if(NR!=1)exit 1}' "$C/final_gpu.csv"
nvidia-smi --query-compute-apps=pid,process_name --format=csv,noheader > "$C/final_apps.csv"
test ! -s "$C/final_apps.csv"
ps -C python,python3,python3.12 -o pid=,comm=,args= | awk '/[p]ilot_c_stage1_v1_1.py|[h]ost_resource_guard.py|[z]oo_replay_c_v1_1.py/ {print $1,$2}' > "$C/stage_processes.txt" || test ! -s "$C/stage_processes.txt"
test ! -s "$C/stage_processes.txt"
echo 'No GPU compute processes or remaining Stage 1 Python processes'
cat "$C/torch_teardown.json"
