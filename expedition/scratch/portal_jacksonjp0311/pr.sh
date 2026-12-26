for file in api/*.pulls.json; do
 repo=${file#api/};repo=${repo%.pulls.json}
 for pr in $(jq -r '.[].number' "$file");do
 sha=$(jq -r ".[]|select(.number==$pr)|.sha" "$file")
 dst="$C/pr/$repo-$pr"
 mkdir -p "$dst"
 if ! test -s "tips/$repo.pr$pr.json";then
 gh api "repos/$U/$repo/pulls/$pr/files?per_page=100" --paginate --jq '.[]|{filename,status,additions,deletions,sha}'|jq -s . >"tips/$repo.pr$pr.json"
 fi
 git -C "$C/$repo" -c pack.threads=1 fetch --depth=1 --filter=blob:limit=350k -q origin "$sha" || continue
 git -C "$C/$repo" ls-tree -r "$sha" >"$dst/.tree"
 ln -s "$C/$repo/.git" "$dst/.git"
 GIT_NO_LAZY_FETCH=1 run_small_python extract.py "$dst"
 done
done
