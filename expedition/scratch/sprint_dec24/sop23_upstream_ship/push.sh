set -euo pipefail
dir=audit/Superintelligence-4/src
gh api repos/ahrazzle/Superintelligence-4 --jq '[.full_name,.fork,.parent.full_name,.private]' | jq -e '.==["ahrazzle/Superintelligence-4",true,"CyberTofue/Superintelligence-4",false]'
sha256sum -c verification/approved.sha256
test "$(git -C "$dir" rev-parse HEAD^)" = "$(cat audit/Superintelligence-4/head)"
git -C "$dir" diff --src-prefix=c/ --dst-prefix=i/ HEAD^ HEAD |cmp - results/patch.diff
git -C "$dir" -c credential.helper= -c 'credential.helper=!gh auth git-credential' push https://github.com/ahrazzle/Superintelligence-4.git HEAD:refs/heads/fix/packed-padding-mask
test "$(gh api repos/ahrazzle/Superintelligence-4/commits/fix/packed-padding-mask --jq .sha)" = "$(git -C "$dir" rev-parse HEAD)"
