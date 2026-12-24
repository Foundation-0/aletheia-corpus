set -euo pipefail
target=review/tools/lexfree-mtf-layer2-scaling
mkdir -p "$target"
(
 cd corrected
 sha256sum PROTOCOL.md README.md *.py *.sh STAGE1_VERDICT.json *.csv post_mib.txt scaling.svg > SHA256SUMS
 sha256sum -c SHA256SUMS
 cp PROTOCOL.md README.md *.py *.sh STAGE1_VERDICT.json *.csv post_mib.txt scaling.svg SHA256SUMS "../$target/"
)
bash .prose_gate.sh "$target/README.md" "$target/PROTOCOL.md" "$target/scaling.svg" PR.md
if grep -nEr '(/home/[[:alnum:]]|Strike [0-9]|LPI-|SOP-|Wave [0-9]|\bK[1-5]\b|—)' "$target"; then exit 1; fi
git -C review add tools/lexfree-mtf-layer2-scaling
git -C review diff --cached --check
git -C review diff --cached --stat
cd "$target"
sha256sum --quiet -c SHA256SUMS
python3 -I -B check_codecs.py
python3 -I -B verify_results.py
python3 -I -B check_report.py
python3 -I -B plot.py
sha256sum --quiet -c SHA256SUMS
