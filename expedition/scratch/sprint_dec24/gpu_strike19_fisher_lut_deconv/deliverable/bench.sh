#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
P="$HOME/.venvs/aletheia-gpu/bin/python3"
"$P" -I -B candidate.py
stage(){
    bash guard.sh cold.py "$1" 2>&1 | tee "../run_$1.log"
}
stage reload
for i in 1 2 3; do
    arms=(A BEST)
    if [[ $i == 2 ]]; then arms=(BEST A); fi
    for a in "${arms[@]}"; do stage "decode_${i}_$a"; done
done
"$P" -I -B parity.py
