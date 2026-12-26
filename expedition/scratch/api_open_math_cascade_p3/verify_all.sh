#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
ulimit -v 155648
python="$HOME/.venvs/aletheia-gpu/bin/python3"
run_verification() {
    local mode="$1"
    shift
    "$python" "$@" verify_pilot3_exact.py > "verify_${mode}.log"
    sha256sum PILOT3_EXACT_CERT.json >> "verify_${mode}.log"
    cat "verify_${mode}.log"
}
run_verification normal -I -B
run_verification optimized -I -O -B
cmp verify_normal.log verify_optimized.log
run_verification warnings -I -B -W error
cmp verify_normal.log verify_warnings.log
sha256sum PILOT3_EXACT_CERT.json > PILOT3_EXACT_CERT.sha256
sha256sum --check PILOT3_EXACT_CERT.sha256
