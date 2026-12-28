#!/usr/bin/env bash
# Future exclusive GPU slot only. No stage is run by the CPU verification.
set -euo pipefail
cd "$(dirname "$0")"
[[ ${1:-} == --exclusive-slot ]] || { echo "Requires --exclusive-slot on an idle board" >&2; exit 2; }
src=../../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src
export HF_HUB_OFFLINE=1 TRANSFORMERS_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export HF_HUB_CACHE="$HOME/.cache/huggingface/hub"
export HYBRID_ROOT="$HOME/hf-releases/dory-2.0-4b-spheremap-v4-lut4"
export HYBRID_RUNTIME=dory_lut4_v4
export NVML_MODULE="$HOME/.cache/uv/archive-v0/X8UZq4GYaYf9MKdl/pynvml.py"
export PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3"
export GPU_SMI="$(command -v nvidia-smi)"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 TOKENIZERS_PARALLELISM=false
export TRITON_DEFAULT_FP_FUSION=1 PYTHONUNBUFFERED=1
unset TRITON_INTERPRET
out=$(head -n1 execution.txt)
test -f "$out/strike11-33.util"
test ! -e "$out/reference-lens.json"
cp reference.py "$out/src/"
mkdir -m 700 /tmp/g11_scratch
trap 'rm -rf -- /tmp/g11_scratch' EXIT
export BLOCK_CACHE="/tmp/g11_scratch" TMPDIR="/tmp/g11_scratch" TRITON_CACHE_DIR="/tmp/g11_scratch/triton"
export XDG_CACHE_HOME="/tmp/g11_scratch" CUDA_CACHE_PATH="/tmp/g11_scratch/cuda" HF_HOME="/tmp/g11_scratch/hf"
export HF_MODULES_CACHE="/tmp/g11_scratch/modules" TORCH_HOME="/tmp/g11_scratch/torch"
CUDA_VISIBLE_DEVICES="" python3 -I -B "$src/check_inputs.py"
cd "$out"
for stage in lens; do
  export CUDA_VISIBLE_DEVICES=0
  set +e
  time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 \
    python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$PYTHON" -I -B src/launch.py reference "$stage"
  rc=$?
  set -e
  sleep 2
  mib=$("$GPU_SMI" --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
  util=$("$GPU_SMI" --id=0 --query-gpu=utilization.gpu --format=csv,noheader,nounits)
  echo "post $stage $mib MiB $util % rc=$rc"
  echo "$util" > "reference-$stage.util"
  [[ $util == 0 ]]
  echo "$mib" > "reference-$stage.mib"
  [[ $mib =~ ^[0-9]+$ && $mib -lt 50 ]]
  (( rc == 0 )) || exit "$rc"
done
