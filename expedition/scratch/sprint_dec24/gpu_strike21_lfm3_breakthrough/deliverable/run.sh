#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${PYTHON_BIN:?}"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=2
cpu() {
    CUDA_VISIBLE_DEVICES="" "$PYTHON_BIN" -I -B "$@"
}
gpu() {
    : "${PROCESS_RUNNER:?}" "${LFM3_BASE_MODEL:?}" "${CORPUS_CACHE_DIR:?}" "${WORK_CACHE_DIR:?}"
    "$PROCESS_RUNNER" "$PWD/$1" "${@:2}"
}
case "${1:-}" in
    calibrate)
        test ! -e results/freeze.sha256
        gpu start.py
        for stage in second gs third; do gpu sequential.py "$stage"; done
        for kind in global per_proj; do gpu centroids.py "$kind"; done
        gpu ablation.py
        gpu choose.py
        cpu freeze.py
        ;;
    evaluate)
        sha256sum -c results/freeze.sha256
        gpu evaluate.py
        cpu audit.py
        if grep -q '^  "quality_pass": true' results/audit.json; then
            cpu candidate.py
            gpu cold.py reload
            for trial in 1_A 1_BEST 2_BEST 2_A 3_A 3_BEST; do
                gpu cold.py "decode_$trial"
            done
            cpu parity.py
        fi
        ;;
    verify)
        cpu test_cpu.py
        cpu -O test_cpu.py
        cpu -W error test_cpu.py
        ;;
    *) echo "Usage: bash run.sh calibrate|evaluate|verify"; exit 2 ;;
esac
