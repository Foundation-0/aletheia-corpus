#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 FLA_TILELANG=0
export HF_DATASETS_OFFLINE=1 TRANSFORMERS_OFFLINE=1 TOKENIZERS_PARALLELISM=false
py=$HOME/.venvs/aletheia-gpu/bin/python3
guard=(python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 --)
all=0
if (( !$# )); then
    all=1
    bash verify.sh
    sha256sum -c input_hashes.log
    set -- reference Q1 Q2_50 Q2_75 Q3_50 Q3_75 recurrent parallel
fi
admit() {
    local log=$1 status
    shift
    for attempt in {1..90}; do
        status=0
        "${guard[@]}" "$@" > "$log" 2>&1 || status=$?
        if ! grep -Eq '^ERROR\[(HEAVY_LEAN_CONFLICT|LOADER_LOCK_HELD|POOL_FULL|GPU_MEMORY_BUSY|GPU_COMPUTE_BUSY|HEAVY_LOADER_CONFLICT)' "$log"; then
            return "$status"
        fi
        sleep 5
    done
    return 2
}
for phase in "$@"; do
    case "$phase" in reference|Q1|Q2_50|Q2_75|Q3_50|Q3_75|recurrent|parallel|test) ;; *) exit 2 ;; esac
    status=0
    admit "$phase.log" "$py" -I -B worker.py "$phase" || status=$?
    tail -c 1100 "$phase.log"
    admit "$phase.smi.log" nvidia-smi -i 0 --query-gpu=memory.used --format=csv,noheader,nounits
    cat "$phase.smi.log"
    test "$(cat "$phase.smi.log")" -lt 50
    test "$status" -eq 0 || exit "$status"
done
if (( all )); then
    python3 -I -B finalize.py
fi
