#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
prior="$(realpath ../../gpu_strike12_fullstack_observer_and_kv_bifurcation/deliverable)"
out="${1:-results}"
mkdir -p "$out"
test -z "$(ls -A "$out")" || { echo 'Use an empty output directory' >&2; exit 1; }
export PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3"
export CUDA_VISIBLE_DEVICES=0 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=2 TOKENIZERS_PARALLELISM=false
export TRITON_DEFAULT_FP_FUSION=1 PYTHONUNBUFFERED=1 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
export HF_HUB_CACHE="$HOME/.cache/huggingface/hub"
export HYBRID_ROOT="$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4" HYBRID_RUNTIME=dory_lut4_v4
export NVML_MODULE="$HOME/.cache/uv/archive-v0/X8UZq4GYaYf9MKdl/pynvml.py"
unset TRITON_INTERPRET
export BLOCK_CACHE="$(mktemp -d)"
export NATIVE_LIB="$BLOCK_CACHE/kernels.so"
trap 'rm -f "$NATIVE_LIB"; rmdir "$BLOCK_CACHE/hybrid" "$BLOCK_CACHE" 2>/dev/null || true' EXIT
"$PYTHON" -I -B "$prior/src/check_inputs.py"
"$prior/src/build.sh" "$NATIVE_LIB" lens final
rc=0
time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 600 --timeout-seconds 1200 -- \
    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B eval_arms.py "$out" || rc=$?
for attempt in {1..20}; do
    sleep 1
    read -r mib util < <(nvidia-smi --id=0 --query-gpu=memory.used,utilization.gpu --format=csv,noheader,nounits | tr -d ,)
    if (( mib < 50 && util == 0 )); then
        echo "post-exit $mib MiB $util %"
        if (( rc == 0 )); then
            "$PYTHON" -I -B - "$out/nvml.json" "$mib" "$util" <<'PY'
import json,sys,pathlib
path=pathlib.Path(sys.argv[1])
data=json.loads(path.read_text())
data.update(post_exit_mib=int(sys.argv[2]),post_exit_util_pct=int(sys.argv[3]))
path.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n")
PY
        fi
        exit "$rc"
    fi
done
exit 1
