export GIT_TERMINAL_PROMPT=0 GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_NO_LAZY_FETCH=1
for repo in cortex-artificial-cognition $(jq -sr 'sort_by(.fork,.size) |.[]|select(.name!="cortex-artificial-cognition")|.name' repos.jsonl); do
  dest="$C/$repo"
  if ! test -d "$dest/.git"; then
    timeout 150 git -c pack.threads=1 -c core.deltaBaseCacheLimit=12m clone --depth 1 --single-branch --no-tags --no-checkout --filter=blob:limit=360k "https://github.com/$U/$repo.git" "$dest" >>"$C/clone.log" 2>&1 || { echo "failed $repo" >>sources.log; continue; }
  fi
  git -C "$dest" rev-parse --verify HEAD >"$dest/.snapshot" 2>/dev/null || { echo "empty $repo" >>sources.log; continue; }
  git -C "$dest" ls-tree -r HEAD >"$dest/.tree"
  run_small_python extract.py "$dest" >>sources.log 2>>"$C/ext.err"
done
