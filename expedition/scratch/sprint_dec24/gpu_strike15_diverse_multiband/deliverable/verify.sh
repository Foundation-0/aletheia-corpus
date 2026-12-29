#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1
report=../ASTRA_GPU_STRIKE15_REPORT.md
gate="$HOME/Projects/expedition/scripts/verify_apros_gate.py"
./tests.sh > results/tests.log 2>&1
python3 -I -B diagnostics.py results > results/diagnostics.json
for pass in 1 2; do
    python3 -I -B audit.py results > ../audit.log
    python3 -I -B report.py results > "$report"
    test "$(wc -l < "$report")" -le 65
    python3 -I -B "$gate" --dupes --strict README.md "$report" | tee results/prose.log
    grep -q '0 failure(s), 0 warning(s)' results/prose.log
    test -z "$(find .. -type f \( -name '*.safetensors' -o -name '*.bin' -o -name '*.pt' -o -name '*.pth' \) -print -quit)"
    find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
    sha256sum -c SHA256SUMS > ../checksums.log
done
python3 -I -B -c 'import json,sys;sys.exit(0 if json.load(open("results/audit.json"))["K4"] is True else 1)'
