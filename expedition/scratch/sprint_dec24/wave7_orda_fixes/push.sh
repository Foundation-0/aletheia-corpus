set -euo pipefail
for n in 56 57 12; do
 cd "$W"/repo$n
 repo=$(jq -r .head.repo.full_name "$W"/pr$n.json)
 old=$(jq -r .head.sha "$W"/pr$n.json)
 branch=$(jq -r .head.ref "$W"/pr$n.json)
 test "$(git rev-parse HEAD)" = "$old"
 test -z "$(git diff --name-only)"
 grep -q '0 failure(s), 0 warning(s)' "$W"/gate-stage$n.log
 cmp "$W"/check$n.1.log "$W"/check$n.2.log
 cmp "$W"/check$n.1.log "$W"/check$n.3.log
 grep -qx 'ALL_CHECKS_PASS=1' "$W"/check$n.1.log
 gh api repos/$repo/pulls/$n >"$W"/before$n.json 2>"$W"/hint$n
 jq -e --arg head "$old" --arg branch "$branch" '.head.sha==$head and .head.ref==$branch and .state=="open"' "$W"/before$n.json
 git commit -F "$W"/msg$n.txt
 git rev-parse HEAD |tee "$W"/sha$n
 git -c credential.helper='!gh auth git-credential' push origin HEAD:"refs/heads/$branch"
 test -z "$(git status --porcelain)"
done
