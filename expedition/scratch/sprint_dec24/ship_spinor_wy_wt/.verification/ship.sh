#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=''
repo=Foundation-0/math0
branch=feat/study-spinor-wy-hopf-llg
logs=$(realpath "$(dirname "$0")")
cd "$logs/../math0"
study=studies/spinor-wy-hopf-llg
head_sha=$(git rev-parse HEAD)
base_sha=$(git rev-parse HEAD^)
test "$(git branch --show-current)" = "$branch"
test "$base_sha" = "$(git rev-parse origin/main)"
test -z "$(git status --porcelain)"
test "$(wc -l < "$logs/committed/replays.tsv")" -eq 10
cmp "$logs/source/replays.tsv" "$logs/committed/replays.tsv"
cmp "$study/axiom_audit.log" "$logs/committed/axiom_audit.log"
cmp "$logs/source/oracle-I-B.json" "$logs/committed/oracle-I-B.json"
rg -q '^Build completed successfully' "$logs/committed/build.log"
test ! -d "$study/.lake"
test -z "$(find "$study" -name __pycache__ -o -name '*.pyc')"

gate=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py
python3 -I -B "$gate" --dupes --check-code "$study/README.md" "$study/PROOFS.md" "$logs/commit-readback.txt" "$logs/pr-title.txt" "$logs/pr-body.md" | tee "$logs/prose-pre.log"
rg -Fx 'summary: 0 failure(s), 0 warning(s)' "$logs/prose-pre.log"
gh pr list --repo "$repo" --state all --head "$branch" --json number,state,url,headRefOid > "$logs/duplicate-pr-check.json"
jq -e 'length == 0' "$logs/duplicate-pr-check.json" >/dev/null
remote_before=$(git ls-remote --heads origin "refs/heads/$branch")
test -z "$remote_before"

git push --set-upstream origin "HEAD:refs/heads/$branch"
git ls-remote --exit-code --heads origin "refs/heads/$branch" > "$logs/remote-head.tsv"
test "$(cut -f1 "$logs/remote-head.tsv")" = "$head_sha"
gh pr create --repo "$repo" --base main --head "$branch" --title "$(cat "$logs/pr-title.txt")" --body-file "$logs/pr-body.md" | tee "$logs/pr-url.txt"
