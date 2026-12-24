set -euo pipefail
repo=Foundation-0/incentre-lattices
gh pr list -R "$repo" --limit 300 --json number,files,changedFiles,headRefName,headRefOid > finalprs.json
gh pr view 136 -R "$repo" --json number,url,baseRefName,headRefName,mergeStateStatus,headRefOid,baseRefOid,state,author,mergeable,reviewDecision,title,body > final.json 2> view.err
gh pr checks 136 -R "$repo" --json name,bucket,state,link > ci.json || test "$?" = 8
cat ci.json
python3 -I -B audit.py finalprs.json
