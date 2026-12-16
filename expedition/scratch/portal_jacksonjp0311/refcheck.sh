for r in xerj; do
gh api graphql --paginate -F repo="$r" -f query='query($repo:String!, $endCursor:String){repository(owner:"jacksonjp0311-gif",name:$repo){isPrivate refs(refPrefix:"refs/heads/",first:100,after:$endCursor){pageInfo{hasNextPage endCursor}nodes{name target{oid ... on Commit{committedDate messageHeadline changedFilesIfAvailable}}}}}}' --jq '.data.repository|select(.isPrivate==false)|.refs.nodes[]'|jq -s . >"api/$r.crosscheck.json"
jq length "api/$r.crosscheck.json"
done
