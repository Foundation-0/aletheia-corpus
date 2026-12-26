set -u
get_api(){
  local out="api/$1" endpoint="$2" query="$3"
  if test -s "$out" && jq -e 'type=="array"' "$out" >/dev/null; then return; fi
  for retry in 1 2 3; do
    if gh api "$endpoint" --paginate --jq "$query" > "$C/api.temp" 2>"$C/err"; then jq -s '.' "$C/api.temp" > "$out"; return; fi
    if grep -q "Git Repository is empty" "$C/err"; then echo '[]' > "$out"; echo "empty $1" >>api.log; return; fi
    cat "$C/err" >>api.log; sleep 2
  done
  echo "missing $out" >> api.log
}
get_api orgs.json users/$U/orgs '.[]|.login|@json'
get_api gists.json "users/$U/gists?per_page=100" '.[] |select(.public==true)| {id,description,updated_at,files:(.files|keys)}'
get_api starred.json "users/$U/starred?per_page=100" '.[]|select(.private==false)|.full_name|@json'
for repo in cortex-artificial-cognition $(jq -r '.name' repos.jsonl); do
  base="repos/$U/$repo"
  get_api "$repo.branches.json" "$base/branches?per_page=100" '.[]|{name,sha:.commit.sha}'
  get_api "$repo.pulls.json" "$base/pulls?state=open&per_page=100" '.[]|{number,title,head:.head.label,sha:.head.sha,base:.base.ref,updated_at}'
  if ! test -s "api/$repo.commits.json"; then
    for retry in 1 2 3; do
      if gh api "$base/commits?per_page=5" --jq '[.[]|{sha,date:.commit.committer.date,subject:(.commit.message|split("\n")[0])}]' >"api/$repo.commits.json" 2>"$C/err"; then break; fi
      if grep -qi 'empty' "$C/err"; then echo '[]' > "api/$repo.commits.json"; echo "empty $repo" >>api.log; break; fi
      echo "$repo" >>api.log; cat "$C/err" >>api.log; sleep 2
    done
  fi
done
