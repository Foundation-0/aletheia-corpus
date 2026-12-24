for file in api/*.pulls.json; do
 repo=${file#api/};repo=${repo%.pulls.json}
 for pr in $(jq -r '.[].number' "$file");do
 if ! test -s "tips/$repo.pr$pr.json";then
 gh api "repos/$U/$repo/pulls/$pr/files?per_page=100" --paginate --jq '.[]|{filename,status,additions,deletions,sha}'|jq -s . >"tips/$repo.pr$pr.json"
 fi
 done
done
for file in api/*.branches.json;do
 repo=${file#api/}; repo=${repo%.branches.json}
 if test "$repo" = xerj; then continue; fi
 for sha in $(jq -r '.[]|select(.name!="main")|.sha' "$file"|sort -u);do
 if ! test -s "tips/$sha.json";then
 gh api "repos/$U/$repo/commits/$sha" --jq '{sha,date:.commit.committer.date,subject:(.commit.message|split("\n")[0]),stats,paths:[.files[].filename]}' >"tips/$sha.json" || echo "$repo $sha" >>tips.log
 fi
 done
done
