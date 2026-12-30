#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1-}" in NUM|WIKI|JOINT) name="$1";; *) exit 2;; esac
sha256sum -c PREREGISTRATION.sha256
test ! -e "$name.json"
i=1
while test -e "$name.$i.log"; do ((i+=1)); done
tag="$name.$i"
exec > >(tee "$tag.log") 2>&1
echo "guarded $tag $(date +%s%N)"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=2 PYTHONUNBUFFERED=1 NVIDIA_TF32_OVERRIDE=0
rc=0
time env CUDA_VISIBLE_DEVICES=0 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B worker.py "$tag" || rc=$?
for i in {1..60}; do
    used=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits) || used=unknown
    if [[ $used =~ ^[0-9]+$ ]] && ((used < 50)); then break; fi
    sleep 0.25
done
echo "$(date +%s%N) $rc $used" | tee "$tag.post_mib"
[[ $used =~ ^[0-9]+$ ]] && ((used < 50)) || exit 76
exit "$rc"
