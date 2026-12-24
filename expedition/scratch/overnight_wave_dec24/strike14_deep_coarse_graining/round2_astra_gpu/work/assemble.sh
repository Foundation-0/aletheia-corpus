set -euo pipefail
here=$PWD
cd /tmp/wt_strike14_lhsq_gpu/tools/deep-coarse-graining
python3 -I -B verify_results.py --build
mv width_*.json post_*_mib.txt "$here"
python3 -I -B "$here/compose.py"
sha256sum *.md *.py *.sh *.csv *.json > SHA256SUMS
git add *.md *.py *.sh *.csv *.json SHA256SUMS
git diff --cached --stat
cd "$here"
bash check_final.sh
