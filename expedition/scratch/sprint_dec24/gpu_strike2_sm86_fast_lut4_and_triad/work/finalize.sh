#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
root=$(realpath ../../..)
p="$HOME/.venvs/aletheia-gpu/bin/python3"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=2
cp work/results/{parity*,boundary*} deliverable/results/
if [ -f work/checked/original_device.json ]; then cp work/checked/original* deliverable/results/; fi
cd deliverable
{ cat ../work/intro.md; "$p" -I -B summarize.py; } > BENCHMARK.md
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    "$p" $flags verify.py
    "$p" $flags summarize.py > ../work/tables.txt
    "$p" $flags runtime.py --check
done
for md in *.md; do python3 -I -B "$root/scripts/verify_apros_gate.py" "$md" --dupes --strict; done
if grep -arEn 'GPU_STRIKE2|LOCAL47|LPI-|SOP-|CS-|sprint_dec|/home/|\.html|\bassert\b' .; then exit 1; fi
test -z "$(find . -type f ! \( -name '*.py' -o -name '*.cu' -o -name '*.cuh' -o -name '*.hpp' -o -name '*.cpp' -o -name '*.md' -o -name '*.sh' -o -name '*.csv' -o -name '*.json' -o -name '*.txt' -o -name SHA256SUMS \) -print)"
test -z "$(find . -type l -print)"
bash -n reproduce.sh
find . -type f ! -name SHA256SUMS -printf '%P\0' |LC_ALL=C sort -z|xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS
sha256sum SHA256SUMS
cd ..
"$p" -I -B -W error work/receipt.py > GPU_STRIKE2_RECEIPT.md
wc -l GPU_STRIKE2_RECEIPT.md
test "$(wc -l < GPU_STRIKE2_RECEIPT.md)" -le 55
