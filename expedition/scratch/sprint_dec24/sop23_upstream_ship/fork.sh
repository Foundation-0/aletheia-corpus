set -euo pipefail
test -s verification/approved.sha256
sha256sum -c verification/approved.sha256
bash gate.sh drafts packed
bash recheck.sh Superintelligence-4
test "$(gh api user --jq .login)" = ahrazzle
dir=audit/Superintelligence-4/src
git -C "$dir" diff --src-prefix=c/ --dst-prefix=i/ HEAD^ HEAD |cmp - results/patch.diff
git -C "$dir" log -1 --format=%s |cmp - drafts/packed.title.txt
gh repo fork CyberTofue/Superintelligence-4 --clone=false
