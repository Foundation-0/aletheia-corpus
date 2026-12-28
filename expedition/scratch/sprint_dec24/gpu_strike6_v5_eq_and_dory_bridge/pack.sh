#!/bin/bash
set -euo pipefail
python3 -I -B hygiene.py
python3 -I -B ../../../scripts/verify_apros_gate.py deliverable/README.md --dupes --strict
cd deliverable
find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS > ../verified.log
wc -l ../verified.log
./replay.sh > ../replay.md
sha256sum SHA256SUMS ../replay.md
