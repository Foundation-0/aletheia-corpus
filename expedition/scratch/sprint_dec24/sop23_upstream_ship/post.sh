set -euo pipefail
key=$1
case "$key" in
 config|selection) repo=CyberTofue/Superintelligence-1 ;;
 scale) repo=hzyhhzy/KataGo_Transformer ;;
 packed) repo=CyberTofue/Superintelligence-4 ;;
 *) exit 2 ;;
esac
test ! -e "live/$key.url"
test -s verification/approved.sha256
sha256sum -c verification/approved.sha256
bash gate.sh drafts "$key"
test "$(gh api user --jq .login)" = ahrazzle
bash recheck.sh "${repo#*/}"
args=(--repo "$repo" --title "$(cat "drafts/$key.title.txt")" --body-file "drafts/$key.md")
if [[ "$key" = packed ]]; then
  gh pr create "${args[@]}" --head ahrazzle:fix/packed-padding-mask --base main |tee "live/$key.url"
else
  gh issue create "${args[@]}" |tee "live/$key.url"
fi
url=$(cat "live/$key.url")
bash read_live.sh "$key" "$repo" "${url##*/}"
