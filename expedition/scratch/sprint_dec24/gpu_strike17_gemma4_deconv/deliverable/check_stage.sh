#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
P="$HOME/.venvs/aletheia-gpu/bin/python3"
G="$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=2
dest="$HOME/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv"
out="$PWD/results"
"$P" -I -B -c 'import json,sys;sys.exit(0 if json.load(open("results/audit.json"))["eligible_for_staging"] else 1)'
cd "$dest"
for mode in normal optimized warnings; do
    case $mode in
        normal) opts=(-I -B);;
        optimized) opts=(-I -O -B);;
        warnings) opts=(-I -B -W error);;
    esac
    log="$out/stage_cpu_$mode.log"
    echo "python3 ${opts[*]} test_cpu.py" > "$log"
    "$P" "${opts[@]}" test_cpu.py >> "$log" 2>&1
    echo RC=0 >> "$log"
done
"$P" -I -B "$G" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 --wait-seconds 1800 -- bash -c '
    set -e
    "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B verify_gpu.py
    mem=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits)
    echo "post_exit_mib=$mem"
    test "$mem" -lt 50' > "$out/stage_gpu.log" 2>&1
echo RC=0 >> "$out/stage_gpu.log"
