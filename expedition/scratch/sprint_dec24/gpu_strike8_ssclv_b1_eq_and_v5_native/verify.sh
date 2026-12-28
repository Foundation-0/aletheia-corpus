#!/bin/bash
set -euo pipefail
export LC_ALL=C.UTF-8
python3 -I -B hygiene.py
for src in deliverable/src/*.cu; do
    echo "strict compile $src"
    nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c "$src" -o "temporary/$(basename "$src").o"
done
for f in README RESULTS; do
    python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py "deliverable/$f.md" --dupes --strict
done
(
 cd deliverable
 find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum >SHA256SUMS
 sha256sum -c --status SHA256SUMS
 wc -l SHA256SUMS
 sha256sum SHA256SUMS
 ./reproduce_cpu.sh >../replay.md
 sha256sum ../replay.md
)
python3 -I -B hygiene.py
