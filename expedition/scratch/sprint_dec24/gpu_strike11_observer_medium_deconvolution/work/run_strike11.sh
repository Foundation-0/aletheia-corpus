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
out=$(mktemp -d "$PWD/strike11.XXXXXXXX")
echo "$out"
mkdir "$out/src"
mkdir -m 700 /tmp/g11_scratch
trap 'rm -rf -- /tmp/g11_scratch' EXIT
export BLOCK_CACHE="/tmp/g11_scratch" TMPDIR="/tmp/g11_scratch" TRITON_CACHE_DIR="/tmp/g11_scratch/triton"
export XDG_CACHE_HOME="/tmp/g11_scratch" CUDA_CACHE_PATH="/tmp/g11_scratch/cuda" HF_HOME="/tmp/g11_scratch/hf"
export HF_MODULES_CACHE="/tmp/g11_scratch/modules" TORCH_HOME="/tmp/g11_scratch/torch"
cp "$src"/*.{py,cu,cuh} "$src"/{build.sh,inventory.json} "$out/src/"
cp strike11.py "$out/src/"
# Use the existing monitored launcher. Compile only project.cu or dispatcher.cu.
sed -i 's/cmd != "depth"/mode in ("lens", "pilot")/;s/if cmd in (/if cmd == "strike11" or cmd in (/;s/^                                cmd,$/                                "depth" if mode.isdigit() else "quality",/' "$out/src/launch.py"
sed -i 's/Board only, excluding/GPU board only, excluding/' "$out/src/telemetry.py"
# Retain timed 512-query warmups as separate telemetry.
sed -i '/^        row = timed(s, n, run)$/a\        if n == 512:\n            s.warmups = getattr(s, "warmups", []) + [row]' "$out/src/dispatch.py"
sed -i '/^        board=/i\        warmups=getattr(s, "warmups", []),' "$out/src/launch.py"
sha256sum "$out"/src/* > "$out/inputs.sha256"
CUDA_VISIBLE_DEVICES="" python3 -I -B "$src/check_inputs.py"
cd "$out"
for stage in lens pilot 11 22 33; do
  export CUDA_VISIBLE_DEVICES=0
  set +e
  time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 \
    python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$PYTHON" -I -B src/launch.py strike11 "$stage"
  rc=$?
  set -e
  sleep 2
  mib=$("$GPU_SMI" --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
  util=$("$GPU_SMI" --id=0 --query-gpu=utilization.gpu --format=csv,noheader,nounits)
  echo "post $stage $mib MiB $util % rc=$rc"
  echo "$util" > "strike11-$stage.util"
  [[ $util == 0 ]]
  echo "$mib" > "strike11-$stage.mib"
  [[ $mib =~ ^[0-9]+$ && $mib -lt 50 ]]
  (( rc == 0 )) || exit "$rc"
done
CUDA_VISIBLE_DEVICES="" python3 -I -B ../strike11.py "$out"
