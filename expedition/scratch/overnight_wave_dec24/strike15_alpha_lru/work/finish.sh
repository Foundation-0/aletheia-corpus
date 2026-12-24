set -euo pipefail
d=/tmp/wt_strike15_alpha_lru_gpu/tools/alpha-lru-layer2
cd "$d"
git commit -s -m 'Measure lossless recency coding before second-layer token merges'
git rev-parse HEAD > "$OLDPWD"/receipts/sha
cp -p $(git ls-files .) "$OLDPWD/verified/"
cd "$OLDPWD"
bash check_final.sh
cd "$d"
test -z "$(git status --porcelain)"
git push --set-upstream origin HEAD:refs/heads/feat/alpha-lru-layer2-tokenization
git ls-remote origin refs/heads/feat/alpha-lru-layer2-tokenization
