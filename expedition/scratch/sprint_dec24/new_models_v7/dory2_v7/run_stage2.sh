#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 FLA_TILELANG=0
py=$HOME/.venvs/aletheia-gpu/bin/python3
guard=(python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 --)
all=0
if (( $# == 0 )); then
    sha256sum -c input_hashes.log
    bash verify.sh
    set -- wy strict quality frontier
    all=1
fi
for phase in "$@"; do
    case "$phase" in wy|strict|quality|frontier) ;; *) exit 2 ;; esac
    status=0
    "${guard[@]}" "$py" -I -B bench_dory2_v7_rtx3080.py "$phase" > "$phase.log" 2>&1 || status=$?
    tail -c 1500 "$phase.log"
    "${guard[@]}" nvidia-smi -i 0 --query-gpu=memory.used --format=csv,noheader,nounits | tee "$phase.smi.log"
    test "$(cat "$phase.smi.log")" -lt 50
    test "$status" -eq 0 || exit "$status"
done
if (( all )); then
    "$py" -I -B finalize.py
fi
