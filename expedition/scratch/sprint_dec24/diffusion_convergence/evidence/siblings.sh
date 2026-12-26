set -eu
for name in Moissanite-Labs/{diffusion-ddim-noise-schedule-certs,diffusion-ddpm-ddim-noise-schedule-certs,silistack,quant,hone} aska-physical/heat-diffusion-cranknicolson-certs Foundation-0/verge; do
(
n=${name#*/}
gh api --paginate "repos/$name/branches?per_page=100" --jq '.[]|[.name,.commit.sha]|@tsv' > "$n.refs"
gh api --paginate "repos/$name/pulls?state=open&per_page=100" --jq '.[]|[.number,.title,.head.sha,.base.ref]|@tsv' > "$n.prs"
if [[ $n == silistack || $n == hone ]]; then
sha=$(awk '$1=="main"{print $2}' "$n.refs")
gh api "repos/$name/git/trees/$sha?recursive=1" --jq '.truncated,.tree[].path' > "$n.tree"
fi
) &
done
wait
wc -l *.refs *.prs; grep -i 'diffus\|dllm' *.prs *.tree | head -55
