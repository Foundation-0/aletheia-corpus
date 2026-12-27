set -euo pipefail
for r in ashhart/HKV hzyhhzy/KataGo_Transformer CyberTofue/Superintelligence-{4,1}; do
 d=audit/${r#*/}; mkdir -p "$d"
 gh api "repos/$r" > "$d/meta.json"
 b=$(jq -r .default_branch "$d/meta.json")
 jq -c '[.full_name,.license.spdx_id,.default_branch,.has_issues,.archived,.size,.allow_forking,.open_issues_count]' "$d/meta.json"
 gh api "repos/$r/commits/$b" --jq .sha | tee "$d/head"
 for x in issues pulls; do
 gh api --paginate --slurp "repos/$r/$x?state=all&per_page=100" | jq 'add' > "$d/$x.json"
 jq length "$d/$x.json"
 done
 gh api "repos/$r/git/trees/$(cat "$d/head")?recursive=1" > "$d/tree.json"
 jq -er 'select(.truncated==false) | .tree[].path' "$d/tree.json" > "$d/files"
 grep -Ei 'contributing|license|template|(^|/)cla\b|l4_archive.py|torch_mla.py|mxfp8_kernels.py|^\.github/' "$d/files" || :
done
