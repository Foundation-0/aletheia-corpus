#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
mkdir -p verification
first=''
check_parity_mode() {
    local mode="$1"
    shift
    printf 'Mode %s\n' "$*"
    "$py" "$@" verify_riesz_open_strike.py >"verification/$mode.log"
    cat "verification/$mode.log"
    local sha
    sha=$(sha256sum RIESZ_OPEN_STRIKE_CERT.json | cut -d' ' -f1)
    grep -qx "CERT_SHA256=$sha" "verification/$mode.log"
    if [[ -z "$first" ]]; then
        first="$sha"
        cp RIESZ_OPEN_STRIKE_CERT.json verification/reference.json
    else
        [[ "$sha" == "$first" ]]
        cmp verification/reference.json RIESZ_OPEN_STRIKE_CERT.json
        cmp verification/base.log "verification/$mode.log"
    fi
}
check_parity_mode base -I -B
check_parity_mode optimized -I -O -B
check_parity_mode warnings -I -B -W error
check_parity_mode combined -I -O -B -W error
rm verification/reference.json
printf 'VERIFY_3X_I=PASS COMBINED=PASS\n'
sha256sum verify_riesz_open_strike.py RIESZ_OPEN_STRIKE_CERT.json
