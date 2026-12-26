#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=''
repo=Foundation-0/math0
branch=feat/study-spinor-wy-hopf-llg
logs=$(realpath "$(dirname "$0")")
cd "$logs/../math0"
url=$(cat "$logs/pr-url.txt")
head_sha=$(git rev-parse HEAD)
base_sha=$(git rev-parse HEAD^)
gh pr view "$url" --repo "$repo" --json url,number,state,isDraft,baseRefName,baseRefOid,headRefName,headRefOid,headRepository,headRepositoryOwner,title,body > "$logs/pr-live.json"
jq -e --arg url "$url" --arg head "$head_sha" --arg branch "$branch" '
  .url == $url and .state == "OPEN" and .isDraft == false and .baseRefName == "main"
  and .headRefName == $branch and .headRefOid == $head and .headRepository.name == "math0"
  and .headRepositoryOwner.login == "Foundation-0"
' "$logs/pr-live.json" >/dev/null
python3 -I -B - "$logs" <<'PY'
from pathlib import Path
import json
import sys

logs = Path(sys.argv[1])
record = json.loads((logs / "pr-live.json").read_bytes())
for part in ("title", "body"):
    suffix = "md" if part == "body" else "txt"
    draft = (logs / f"pr-{part}.{suffix}").read_text()
    live = record[part]
    expected = draft if part == "body" else draft.removesuffix("\n")
    if live not in (expected, expected.removesuffix("\n")):
        raise SystemExit(f"Live pull request {part} differs from the submitted text")
    (logs / f"pr-live-{part}.{suffix}").write_text(live + ("" if live.endswith("\n") else "\n"))
footnote = "> Automated posting by agentic team with human oversight."
if record["body"].strip().splitlines()[-1] != footnote:
    raise SystemExit("Missing live attribution")
PY
gate=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py
python3 -I -B "$gate" --dupes "$logs/pr-live-title.txt" "$logs/pr-live-body.md" | tee "$logs/prose-post.log"
rg -Fx 'summary: 0 failure(s), 0 warning(s)' "$logs/prose-post.log"
git ls-remote --exit-code --heads origin "refs/heads/$branch" > "$logs/remote-head-readback.tsv"
test "$(cut -f1 "$logs/remote-head-readback.tsv")" = "$head_sha"
printf 'Clone base %s\n' "$base_sha"
jq '{url, number, state, baseRefName, baseRefOid, headRefName, headRefOid}' "$logs/pr-live.json"
