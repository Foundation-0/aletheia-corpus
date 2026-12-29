#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
P="$HOME/.venvs/aletheia-gpu/bin/python3"
out="$PWD/results"
for f in "$out"/stage_cpu_{normal,optimized,warnings}.log "$out/stage_gpu.log"; do grep -qx RC=0 "$f"; done
cd "$HOME/hf-releases/Gemma-4-E4B-IT-SphereMap-v3-LUT4-Deconv"
"$P" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict README.md > "$out/stage_prose.log"
if grep -nE '—|[REDACTED_SECRET:unix_home_path]|Track S|LPI-|SOP-|EXP-Q|KG-|CS-|AUDIT-|GPU_STRIKE|K-[1-4]' README.md; then exit 1; fi
test -z "$(find . -name __pycache__ -o -name '*.pyc' -o -type l)"
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs -d '\n' sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS > "$out/stage_checksums.log"
sha256sum SHA256SUMS >> "$out/stage_checksums.log"
