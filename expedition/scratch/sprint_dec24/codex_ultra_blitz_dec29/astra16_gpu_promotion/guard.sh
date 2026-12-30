#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1-}" in
  fault_probe.py) name=FAULT ;;
  exp1_operator_matched_wave.py) name=E1 ;;
  exp2_adaptive_gamma.py) name=E2 ;;
  exp3_presync_mixed_graph.py) name=E3 ;;
  *) exit 2 ;;
esac
sha256sum -c PREREGISTRATION.sha256
# Keep the canonical interprocess lock on a read-only fd. The guard itself
# writes its owner record only to our private XDG cache.
exec 9<"$HOME/.cache/aletheia-locks/heavy_model_loader.lock"
flock -n -x 9
if pgrep -x 'lake|lean|leanchecker'; then exit 75; else test "$?" -eq 1; fi
mkdir -p .tmp/{cache,triton,cuda,inductor,extensions}
export TMPDIR="$PWD/.tmp" XDG_CACHE_HOME="$PWD/.tmp/cache" TRITON_CACHE_DIR="$PWD/.tmp/triton" CUDA_CACHE_PATH="$PWD/.tmp/cuda" TORCHINDUCTOR_CACHE_DIR="$PWD/.tmp/inductor" TORCH_EXTENSIONS_DIR="$PWD/.tmp/extensions" TRITON_HOME="$PWD/.tmp" HF_HOME="$PWD/.tmp/hf" TORCH_HOME="$PWD/.tmp/torch"
export HF_HUB_DISABLE_TELEMETRY=1 OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=1 PYTHONUNBUFFERED=1 HF_HUB_OFFLINE=1 WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export CUBLAS_WORKSPACE_CONFIG=:4096:8 NVIDIA_TF32_OVERRIDE=0 CUDA_VISIBLE_DEVICES=0
echo "$name K06 $(date -u +%FT%TZ)"
rc=0
time python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$1" || rc=$?
used=unknown
for i in {1..40}; do
    used=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits) || used=unknown
    if [[ $used =~ ^[0-9]+$ ]] && ((used<50)); then break; fi
    sleep 0.25
done
echo "post_exit_mib=$used rc=$rc"
printf '%s %s %s\n' "$(date +%s%N)" "$rc" "$used" >> "$name.post_mib"
[[ $used =~ ^[0-9]+$ ]] && ((used<50)) || exit 76
exit "$rc"
