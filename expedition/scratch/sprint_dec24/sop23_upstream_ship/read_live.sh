set -euo pipefail
key=$1
repo=$2
number=$3
kind=issues
if [[ $key == packed ]]; then kind=pulls; fi
gh api "repos/$repo/$kind/$number" > "live/$key.json"
jq -e --arg repo "$repo" --arg num "$number" --arg kind "$kind" '(.state=="open") and (.user.login=="ahrazzle") and (.html_url==("https://github.com/"+$repo+"/"+(if $kind=="pulls" then "pull" else "issues" end)+"/"+$num))' "live/$key.json" >/dev/null
jq -r .title "live/$key.json" > "live/$key.title.txt"
jq -j .body "live/$key.json" > "live/$key.md"
bash gate.sh live "$key" |tee "results/$key.live.log"
cmp "drafts/$key.title.txt" "live/$key.title.txt"
cmp "drafts/$key.md" "live/$key.md"
jq -r .html_url "live/$key.json"
