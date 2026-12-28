set -euo pipefail
export OMP_NUM_THREADS=2 CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for f in README.md FINDINGS.md REPORT.md; do
    python3 -I -B "$G" "$f" --dupes --strict
done
test -z "$(find . -name .lake -o -name __pycache__ -o -name '*.pyc')"
test "$(wc -l < results/oracles.txt)" -eq 6
test "$(grep -c 'RC=0' results/oracles.txt)" -eq 6
test "$(grep -c 'RC=0' results/formal.txt)" -eq 2
test "$(grep -c '^namespace N' lean/Frontier.lean)" -eq 35
test "$(find data/codes -name '*.json'|wc -l)" -eq 35
if grep -riEn '/home/|\b(cloud1|local3|local11|astra|codex|gpt|claude|chatgpt|openai|nvidia|google|gemini|anthropic|ibm|microsoft|vendor|model)\b' --exclude=SHA256SUMS .; then exit 1; fi
if grep -nE '\b(sorry|admit|axiom|native_decide|Mathlib)\b' lean/Frontier.lean; then exit 1; fi
if grep -nE '\bassert\b' src/*.py; then exit 1; fi
if grep -nP '\x{2014}|notably|importantly|worth noting|at its core|i would say|right shape|right direction|once this ships|when this merges|should be closed' *.md; then exit 1; fi
python3 -I -B src/emit.py
python3 -I -B src/board.py "$W/board.json" "$W/checkboard.csv"
cmp "$W/checkboard.csv" data/board.csv
find . -type f ! -name SHA256SUMS -printf '%P\0' |LC_ALL=C sort -z |xargs -0 sha256sum > SHA256SUMS
sha256sum --check --strict SHA256SUMS > "$W/checked.txt"
wc -l SHA256SUMS "$W/checked.txt"
sha256sum SHA256SUMS
