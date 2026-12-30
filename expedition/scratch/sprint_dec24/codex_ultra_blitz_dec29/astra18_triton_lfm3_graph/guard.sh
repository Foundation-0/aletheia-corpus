#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1-}" in E1|E2|E3|NUM) name=$1;; *) exit 2;; esac
export HF_HUB_OFFLINE=1 HF_HUB_DISABLE_TELEMETRY=1 WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1 NVIDIA_TF32_OVERRIDE=0 CUDA_VISIBLE_DEVICES=0 CUBLAS_WORKSPACE_CONFIG=:4096:8 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True TRITON_DEFAULT_FP_FUSION=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 PYTHONUNBUFFERED=1 TOKENIZERS_PARALLELISM=false
sha256sum -c PREREGISTRATION.sha256
test ! -e "$name.json"
attempt=1
while test -e "$name.$attempt.log"; do ((attempt+=1)); done
id="$name.$attempt"
exec > >(tee "$id.log") 2>&1
echo "guarded $id $(date +%s%N)"
rc=0
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 8 --require-gpu-idle --timeout-seconds 900 --wait-seconds 120 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B worker.py "$id" || rc=$?
for i in {1..60}; do
  used=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits) || used=unknown
  if [[ $used =~ ^[0-9]+$ ]] && ((used<=50)); then break; fi
  sleep 0.25
done
echo "$(date +%s%N) $rc $used" | tee "$id.post_mib"
[[ $used =~ ^[0-9]+$ ]] && ((used<=50)) || exit 76
exit "$rc"
