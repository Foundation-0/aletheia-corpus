#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3"
export CUDA_VISIBLE_DEVICES=0 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2 TOKENIZERS_PARALLELISM=false
export TRITON_DEFAULT_FP_FUSION=1 PYTHONUNBUFFERED=1 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export HF_HUB_CACHE="$HOME/.cache/huggingface/hub"
export HYBRID_ROOT="$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4" HYBRID_RUNTIME=dory_lut4_v4
export NVML_MODULE="$HOME/.cache/uv/archive-v0/X8UZq4GYaYf9MKdl/pynvml.py"
unset TRITON_INTERPRET
export TMPDIR="$(realpath ..)/work"
mkdir -p "$TMPDIR"
export TRITON_CACHE_DIR="$TMPDIR/triton" CUDA_CACHE_PATH="$TMPDIR/cuda" TORCHINDUCTOR_CACHE_DIR="$TMPDIR/torch" NATIVE_LIB="$TMPDIR/kernels.so"
out="${1:-results}"
stage="${2:-all}"
mkdir -p "$out"
if [[ "$stage" != resume ]]; then
    test -z "$(ls -A "$out")"
    "$PYTHON" -I -B fingerprint.py > "$out/pre.json"
fi
function guarded_run() {
    local rc=0
    time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --wait-seconds 600 --timeout-seconds 1800 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B experiment.py "$out" "$1" || rc=$?
    for attempt in {1..20}; do
        sleep 1
        read -r mib util < <(nvidia-smi --id=0 --query-gpu=memory.used,utilization.gpu --format=csv,noheader,nounits | tr -d ,)
        if (( mib < 50 && util == 0 )); then
            echo "post-exit $mib MiB $util %"
            if (( rc == 0 )); then
                echo "$mib" > "$out/$1.post_exit_mib"
            fi
            return "$rc"
        fi
    done
    return 1
}
if [[ "$stage" != resume ]]; then guarded_run baseline; fi
if [[ "$stage" != baseline ]]; then
    ./build.sh "$NATIVE_LIB" lens final
    guarded_run cascade
fi
"$PYTHON" -I -B fingerprint.py > "$out/post.json"
cmp "$out/pre.json" "$out/post.json"
