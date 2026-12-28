#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=2
p="$HOME/.venvs/aletheia-gpu/bin/python3"
g="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
export ALLOW_DEVICE=1 CUDA_VISIBLE_DEVICES=0
out=${OUT:-$(mktemp -d "$PWD/../measure.XXXXXXXX")}
mkdir -p "$out"
out=$(realpath "$out")
tmp=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp" CUDA_CACHE_PATH="$tmp/cache"
base=$PWD
run_stage(){
    local name=$1 rc=0 used
    local flags=(-std=c++17 -O3 -arch=sm_86 -shared -Xcompiler=-fPIC)
    case $name in
        original)
            cp -r src tests "$tmp/"
            nvcc "${flags[@]}" --ftz=false --fmad=false "$tmp/src/cuda/bench.cu" -o "$tmp/original.so" ;;
        boundary) nvcc "${flags[@]}" --use_fast_math -DINTERMEDIATE sm86_spheremap_v4_fast.cu -o "$tmp/boundary.so" ;;
        fast|parity)
            nvcc "${flags[@]}" --use_fast_math sm86_spheremap_v4_fast.cu -o "$tmp/$name.so"
            if [[ $name == parity ]]; then
                g++ -O3 -std=c++17 -fPIC -shared -ffp-contract=off tests/parity.cpp -o "$tmp/ordered.so"
            fi ;;
        triad|fidelity) ;;
        *) exit 2 ;;
    esac
    for ((attempt=0;attempt<=${ADMISSION_RETRIES:-180};attempt++)); do
        rc=0
        (cd "$out" && python3 -I -B "$g" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$p" -I -B "$base/runtime.py" "$name" "$tmp/$name.so") 2>"$tmp/guard.log" || rc=$?
        cat "$tmp/guard.log" >&2
        if ((rc==0)) || ! grep -Eq '^ERROR\[(HEAVY_LEAN_CONFLICT|POOL_FULL|LOW_MEM|MEM_AVAILABLE)' "$tmp/guard.log"; then
            break
        fi
        sleep 3
    done
    for i in {1..10}; do
        used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits -i 0)
        if [[ $used =~ ^[0-9]+$ ]] && ((used<50)); then
            echo "$used" | tee "$out/$name.teardown_mib.txt"
            return "$rc"
        fi
        sleep 1
    done
    return 1
}
if (($#==0)); then set -- original fast fidelity triad parity boundary; fi
for stage in "$@"; do run_stage "$stage"; done
echo "$out"
