#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c results/preregistration.sha256
sha256sum -c results/diagnostic.sha256
stage() {
    local name=$1
    shift
    bash guard.sh "$@" 2>&1 | tee "../run_${name}.log"
}
case "${1:-all}" in
    all|start) stage start start.py ;;&
    all|multi) stage multi march.py ;;&
    all|sensitivities|weighted) stage sensitivities fisher.py sensitivities ;;&
    all|fisher|weighted) stage fisher fisher.py fit ;;&
    all|centroids) stage centroids centroids.py ;;&
    all|selection) stage selection choose.py ;;&
    all|evaluation) stage evaluation evaluate.py ;;&
esac
if [[ "${1:-all}" == all || "${1:-all}" == evaluation ]]; then
    HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B audit.py
fi
