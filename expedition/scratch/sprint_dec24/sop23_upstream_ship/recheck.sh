set -euo pipefail
d=audit/$1
repo=$(jq -r .full_name "$d/meta.json")
gh api "repos/$repo" > "$d/latest.json"
jq -e --slurpfile old "$d/meta.json" '(.private==false) and (.archived==false) and .has_issues and .has_pull_requests and (.license.spdx_id==$old[0].license.spdx_id) and (.default_branch==$old[0].default_branch) and (.full_name==$old[0].full_name)' "$d/latest.json" >/dev/null
sha=$(gh api "repos/$repo/commits/$(jq -r .default_branch "$d/meta.json")" --jq .sha)
echo "$repo $sha"
test "$sha" = "$(cat "$d/head")"
for kind in issues pulls; do
  gh api --paginate --slurp "repos/$repo/$kind?state=all&per_page=100" | jq 'add' >"$d/$kind.now.json"
  filter='[.[]|[.number,.state,.title,.body,.comments,.head.sha]] | sort'
  expected="$d/$kind.json"
  if [[ "$kind" = issues && -f "$d/expected.json" ]]; then expected="$d/expected.json"; fi
  if ! diff -u <(jq "$filter" "$expected") <(jq "$filter" "$d/$kind.now.json") >/dev/null; then
    echo "Changed $kind, stop for inspection"
    exit 1
  fi
  jq -r "length | \"$kind: \(.)\"" "$d/$kind.now.json"
done
