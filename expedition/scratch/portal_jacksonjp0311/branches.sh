for repo in WeightBridge WeightCrack PacketLM interior-web-transformer Cortex; do
 for sha in $(jq -r '.[]|select(.name|test("tool-transfer|equal-check|feasibility-repair|alignment-v3|gsi-ii6"))|.sha' api/$repo.branches.json); do
  git -C "$C/$repo" fetch -q --depth=1 --filter=blob:limit=360k origin "$sha" || continue
  dest="$C/branch/$repo"
  mkdir -p "$dest"
  echo "$sha" > "$dest/.snapshot"
  ln -s "$C/$repo/.git" "$dest/.git"
  git -C "$C/$repo" ls-tree -r "$sha" >"$dest/.tree"
  GIT_NO_LAZY_FETCH=1 run_small_python extract.py "$dest"
 done
done
