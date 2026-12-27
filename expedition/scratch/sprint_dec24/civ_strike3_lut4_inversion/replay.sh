#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir /tmp/lut4_inversion_bench
clear_reference_data() {
    local dir=/tmp/lut4_inversion_bench
    rm -f "$dir"/{qwen,gemma,spark}{primary,wt}.ref "$dir"/sparkchat.ref "$dir"/{spark,gemma}.acts
    rmdir "$dir"
}
trap clear_reference_data EXIT
for t in qwen spark gemma; do bash guard.sh run.py "$t" bf ih > "$t.log" 2>&1; done
bash r4.sh
bash modes.sh
python3 -I -B report.py
python3 -B compare.py
