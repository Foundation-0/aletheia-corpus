#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1
p="$HOME/.venvs/aletheia-gpu/bin/python3"
stage() {
    bash guard.sh experiment.py "$1" 2>&1 | tee "../run_$1.log"
}
case "${1:-all}" in
    all|fit)
        bash guard.sh preflight.py 2>&1 | tee ../run_preflight.log
        bash guard.sh corpus.py 2>&1 | tee ../run_corpus.log
        stage fit
        [[ ${1:-all} != fit ]] || exit 0
        ;;&
    all|eval)
        for arm in teacher A N_scale S R S+R reload; do stage "$arm"; done
        ;;&
    all|eval|speed)
        winner=$("$p" -I -B -c 'import json; print(json.load(open("results/selection.json"))["winner"])')
        for pair in 1 2 3; do
            arms=(A "$winner")
            if [[ $pair == 2 ]]; then arms=("$winner" A); fi
            for arm in "${arms[@]}"; do stage "decode_${pair}_$arm"; done
        done
        ;;
esac
