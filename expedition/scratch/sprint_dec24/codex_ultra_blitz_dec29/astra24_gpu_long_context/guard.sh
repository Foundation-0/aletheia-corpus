#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1-}" in NUM|W1024|W2048|W4096|W8192|J24017|J24043|J24089) name="$1";; *) exit 2;; esac
sha256sum -c PREREGISTRATION.sha256
test ! -e "raw/$name.json"
i=1
while test -e "raw/$name.$i.log"; do ((i+=1)); done
tag="raw/$name.$i"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=2 PYTHONUNBUFFERED=1 NVIDIA_TF32_OVERRIDE=0
export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export TRITON_DEFAULT_FP_FUSION=1
python_bin="${VIRTUAL_ENV_GPU:-$HOME/.venvs/aletheia-gpu}/bin/python3"
guard="${HOST_RESOURCE_GUARD:-$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py}"
rc=0
"$python_bin" -I -B "$guard" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$python_bin" -I -B run_benchmark.py "$tag" 2>&1 | sed -u "s|$HOME|~|g" | tee "$tag.log" || rc=$?
for i in {1..60}; do
    used=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits) || used=unknown
    if [[ $used =~ ^[0-9]+$ ]] && ((used < 50)); then break; fi
    sleep 0.25
done
echo "$(date +%s%N) $rc $used" | tee "$tag.post_mib"
[[ $used =~ ^[0-9]+$ ]] && ((used < 50)) || exit 76
exit "$rc"
