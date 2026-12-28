#!/usr/bin/env bash
# Future exclusive GPU slot only. No stage is run by the CPU verification.
set -euo pipefail
cd "$(dirname "$0")"
[[ ${1:-} == --exclusive-slot ]] || { echo "Requires --exclusive-slot on an idle board" >&2; exit 2; }
src=../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/src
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
mkdir "$out/src" "$out/tmp"
export BLOCK_CACHE="$out/tmp" TMPDIR="$out/tmp" TRITON_CACHE_DIR="$out/tmp/triton"
export XDG_CACHE_HOME="$out/tmp" CUDA_CACHE_PATH="$out/tmp/cuda" HF_HOME="$out/tmp/hf"
export HF_MODULES_CACHE="$out/tmp/modules" TORCH_HOME="$out/tmp/torch"
cp "$src"/*.{py,cu,cuh} "$src"/{build.sh,inventory.json} "$out/src/"
cp strike11.py "$out/src/"
# Use the existing monitored launcher. Compile only project.cu or dispatcher.cu.
sed -i 's/cmd != "depth"/mode in ("lens", "pilot")/;s/if cmd in (/if cmd == "strike11" or cmd in (/;s/^                                cmd,$/                                "depth" if mode.isdigit() else "quality",/' "$out/src/launch.py"
sha256sum "$out"/src/* > "$out/inputs.sha256"
CUDA_VISIBLE_DEVICES="" python3 -I -B "$src/check_inputs.py"
cd "$out"
for stage in lens pilot 11 22 33; do
  time env CUDA_VISIBLE_DEVICES=0 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
    python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- \
    "$PYTHON" -I -B src/launch.py strike11 "$stage"
  sleep 1
  mib=$("$GPU_SMI" --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
  echo "$mib" > "strike11-$stage.mib"
  [[ $mib =~ ^[0-9]+$ && $mib -lt 50 ]]
done
CUDA_VISIBLE_DEVICES="" python3 -I -B ../strike11.py "$out"
