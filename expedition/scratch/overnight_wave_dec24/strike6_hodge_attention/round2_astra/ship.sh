set -euo pipefail
source env.sh
wt=/tmp/wt_strike6_hodge_attn
rel=experiments/hodge-split-attention
dest="$wt/$rel"
mkdir -p "$dest/receipts"
cp README.md HODGE*.md STAGE1_VERDICT.json run_guarded.sh gpu_bench_hodge_attention.py verify_hodge_attn_exact_q.py check_exact.sh test_hodge.py verify_run.py "$dest/"
cp receipts/*.csv receipts/post_run.txt "$dest/receipts/"
cd "$dest"
sha256sum README.md HODGE*.md *.py *.sh STAGE1_VERDICT.json receipts/* >SHA256SUMS
sha256sum -c SHA256SUMS
sha256sum SHA256SUMS
git add .
git diff --cached --check
git diff --cached --stat
git diff --exit-code
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --strict --dupes README.md HODGE*.md
if grep -rinE '—|–|&mdash|textemdash|LPI-|SOP-|KG-|Track S|AUDIT-|Strike[ _-]?6|Round[ _-]?[12]|Neon|Astra|Opus|Claude|Gemini|/home/|gh[pousr]_[a-zA-Z0-9]+|github_pat_|BEGIN [A-Z ]*PRIVATE KEY|hf_[0-9a-zA-Z]{12,}|sk-[a-zA-Z0-9]{20,}|AKIA[A-Z0-9]{16}' .; then exit 1; fi
find . -type f | grep -Eiv '\.(py|md|sh|csv|json|txt)$|/SHA256SUMS$' && exit 1
./check_exact.sh
python3 -I -B verify_run.py
CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 "$BENCH_PYTHON" -B test_hodge.py -v
git diff --exit-code
