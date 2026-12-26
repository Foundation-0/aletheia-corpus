#!/bin/bash
# Run in an empty sibling directory to preserve the measured receipts.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d ../ridge-replay.XXXXXXXX)
printf 'Replay directory %s\n' "$out"
cp -- *.py *.sh operator_audit.json "$out/"
cd "$out"
env CUDA_VISIBLE_DEVICES='' [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B test_cpu.py
python3 -I -B corpus.py
bash guarded.sh device.py
mv idle.json preflight.json
for job in geometry.py bench.py recall.py language.py; do
    status=0
    bash guarded.sh "$job" || status=$?
    bash guarded.sh device.py
    if ((status != 0)); then exit "$status"; fi
done
python3 -I -B verify.py --write
python3 -I -B report.py
sha256sum -- *.py *.sh *.json *.md > SHA256SUMS
sha256sum -c SHA256SUMS
