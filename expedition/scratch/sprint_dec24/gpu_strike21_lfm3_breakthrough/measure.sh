#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-all}" in
    all)
        ./gpu.sh ablation deliverable/ablation.py
        ./gpu.sh selection deliverable/choose.py
        ;&
    freeze)
        ./cpu.sh deliverable/freeze.py | tee run_freeze.log
        ;&
    evaluation)
        (cd deliverable && sha256sum -c results/freeze.sha256) >freeze_check.log
        cp ../gpu_strike20_gauss_seidel_deconv/deliverable/reference.json deliverable/
        ./gpu.sh evaluation deliverable/evaluate.py
        ;&
    audit)
        ./cpu.sh deliverable/audit.py | tee run_audit.log
        if ! grep -q '^  "quality_pass": true' deliverable/results/audit.json; then echo KEEP_M2_V2; exit 0; fi
        ./cpu.sh deliverable/candidate.py | tee run_candidate.log
        ;&
    reload)
        ./gpu.sh reload deliverable/cold.py reload
        ;&
    decode)
        for k in 1_A 1_BEST 2_BEST 2_A 3_A 3_BEST; do
            ./gpu.sh decode_$k deliverable/cold.py decode_$k
        done
        ;&
    parity)
        ./cpu.sh deliverable/parity.py | tee run_parity.log
        if grep -q PROMOTE_V3 deliverable/results/parity.json; then
            ./cpu.sh deliverable/stage.py >run_stage.log
            eval "$(grep '^export RELEASE_DIR' guard.sh)"
            ./gpu.sh release_gpu "$RELEASE_DIR/verify_gpu.py"
        fi ;;
esac
