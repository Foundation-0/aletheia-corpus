#!/bin/bash
set -eu
run_gpu_job() {
    bash gpu.sh "$1" "$2" > "$1-$2.log" 2>&1 || { tail -40 "$1-$2.log"; return 1; }
    tail -4 "$1-$2.log"
}
run_gpu_job parity base
run_gpu_job roundtrip base
run_gpu_job evaluate base
for mode in opt warn; do
    run_gpu_job parity "$mode"
    run_gpu_job evaluate "$mode"
done
bash guard.sh "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B hashes.py | tee hashes.log
