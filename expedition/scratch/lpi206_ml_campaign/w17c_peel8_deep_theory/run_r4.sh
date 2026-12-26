#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export TMPDIR="$PWD" TMP="$PWD" TEMP="$PWD" PYTHONDONTWRITEBYTECODE=1
python_bin="${PYTHON:-$HOME/.venvs/aletheia-gpu/bin/python}"
run_three() {
    local script="$1" stem="$2"
    "$python_bin" -I -B "$script" > "$stem.json"
    "$python_bin" -I -O -B "$script" > "${stem}_opt.json"
    "$python_bin" -I -B -W error "$script" > "${stem}_werr.json"
    cmp "$stem.json" "${stem}_opt.json"
    cmp "$stem.json" "${stem}_werr.json"
    sha256sum "$stem.json" "${stem}_opt.json" "${stem}_werr.json"
}
run_three analyze_w16a_microstructure.py analysis
run_three verify_swiglu_asymmetry_and_w16a.py verification
# Optional companion data, kept outside the two primary hashes.
if [[ -f ../w17a_work/r4_norm.json ]]; then
    run_three audit_peel9_snapshot.py peel9
fi
