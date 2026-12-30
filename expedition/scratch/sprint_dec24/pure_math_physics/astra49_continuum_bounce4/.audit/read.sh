set -e
for p in 101 102 104 106; do (
for path in pulls/$p issues/$p/comments pulls/$p/comments pulls/$p/reviews pulls/$p/commits; do
  gh api --paginate "repos/Foundation-0/continuum/$path?per_page=100" | jq -s 'if (.[0]|type)=="array" then add else .[0] end' > ".audit/$p-${path##*/}.json"
done
) & done
wait
