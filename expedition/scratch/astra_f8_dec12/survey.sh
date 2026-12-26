set -eu
D="$F/$1"; mkdir -p "$D"; date -u > "$D/time"
git for-each-ref --format='%(objectname) %(refname:short) %(committerdate:iso8601-strict) %(subject)' refs/remotes/origin > "$D/refs"
git log --format='%H%x09%cI%x09%s' --remotes=origin ^080f6dbb8 > "$D/commits.tsv"
git log --format='%H%x09%cI%x09%s' --remotes=origin --since-as-filter="$(git show -s --format=%cI 080f6dbb8)" ^080f6dbb8 > "$D/fresh.tsv"
cut -f1 "$D/fresh.tsv"|sort > "$D/new"
while read -r oid ref tail; do
  test "$ref" != origin/HEAD || continue
  git rev-list "$oid" ^080f6dbb8|sort > "$D/all"
  comm -12 "$D/all" "$D/new" |awk -v b="$ref" '{print b"\t"$0}' >> "$D/branch-fresh.tsv"
  awk -v b="$ref" '{print b"\t"$0}' "$D/all" >> "$D/branch-range.tsv"
done < "$D/refs"
rm "$D/all" "$D/new"
gh pr list -R "$R" --state open --limit 25 --json number,title,headRefName,headRefOid,baseRefName,mergeable --jq '.[]|[.number,.headRefName,.headRefOid,.baseRefName,.mergeable,.title]|@tsv' > "$D/top25.tsv"
gh api --paginate "repos/$R/pulls?state=open&per_page=100" --jq '.[]|[.number,.head.ref,.head.sha,.base.ref,.title,.user.login]|@tsv' > "$D/open-pr.tsv"
gh api --paginate "repos/$R/issues?state=open&per_page=100" --jq '.[]|select(.pull_request == null)|[.number,.title,.comments,([.labels[].name]|join(",")),([.assignees[].login]|join(","))]|@tsv' > "$D/issues.tsv"
gh api --paginate "repos/$R/issues/comments?sort=updated&direction=desc&since=2026-12-12T03:19:30Z&per_page=100" --jq '.[]|[.issue_url,.updated_at,.body]|@tsv' > "$D/comments.tsv"
gh api --paginate "repos/$R/pulls/comments?sort=updated&direction=desc&since=2026-12-12T03:19:30Z&per_page=100" --jq '.[]|[.pull_request_url,.updated_at,.body]|@tsv' > "$D/review-comments.tsv"
gh api --paginate "repos/$R/pulls/1739/comments?per_page=100" --jq '.[]|.body' > "$D/1739-inline"
wc -l "$D"/*
