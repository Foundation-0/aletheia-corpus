set -eu
repo=Foundation-0/incentre-lattices
gh pr checks 136 --repo "$repo" --watch --interval 25 > watch.log 2>&1 || status=$?
gh pr checks 136 --repo "$repo" --json name,bucket,state,link >checks-final.json || status=$?
cat checks-final.json
exit "${status:-0}"
