#!/bin/bash
# One guarded job. Every CUDA process is a sequential child, including each cold timing repeat.
set -euo pipefail
test "${ALETHEIA_RESOURCE_GUARD_ACTIVE:-0}" = 1
P="$HOME/.venvs/aletheia-gpu/bin/python3"
run_child(){
    local used
    used=$(nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits)
    test "$used" -lt 50
    awk '/MemAvailable:/ {exit ($2 < 12*1024*1024)}' /proc/meminfo
    bash worker.sh "$@"
}
if [[ "$1" == second ]]; then run_child cascade B2; fi
if [[ "$1" == train ]]; then
    run_child cascade B1
    run_child cascade B2
fi
if [[ "$1" == train || "$1" == second || "$1" == readout ]]; then
    for label in B1 B2; do run_child readout "$label"; done
    "$P" -I -B freeze.py
fi
if [[ "$1" != decode ]]; then
    for label in teacher A N B1 B2 B3 B2+B3 reload; do run_child evaluate "$label"; done
fi
for pair in 1 2 3; do
    if [[ $pair == 2 ]]; then order="winner A"; else order="A winner"; fi
    for label in $order; do run_child decode "$label" "$pair"; done
done
