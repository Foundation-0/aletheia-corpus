set -eu
repo=/tmp/wt_strike10_spec_splice
cd "$repo/tools/schur-spec-credit"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2
p=~/.venvs/aletheia-gpu/bin/python3
sha256sum -c SHA256SUMS
"$p" -I -B -O -W error report.py
"$p" -I -B check_methods.py -v
cd "$repo"
python3 -I -B scripts/check_lanes.py
python3 -I -B scripts/check_test_coverage.py
BASE=origin/main HEAD=HEAD EVENT_NAME=pull_request bash .github/scripts/check-dco.sh
git status --porcelain
test -z "$(git status --porcelain)"
