set -eu
grep -Fxq 'lake build RC=0' proof.log
grep -Fxq 'Conjectures.FreimanSparse --fresh RC=0' proof.log
grep -Fxq 'odd RC=0' odd.log
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' types.log)" = 5
grep -Fq 'PASS:' rootreplay.log
test "$(git -C wt_1337 status --porcelain)" = ''
test "$(git -C wt_math0 status --porcelain)" = ''
test "$(gh api user --jq .login)" = ahrazzle
test "$(gh api repos/1337isnot1337/solved-conjectures/commits/main -q .sha)" = "$(git -C wt_1337 rev-parse HEAD^)"
gh pr list --repo 1337isnot1337/solved-conjectures --state open --limit 50 --json number,title,headRefName > fresh.json
python3 - <<'PY'
import json
previous={p['number']:p['title'] for p in json.load(open('open.json'))}
for pr in json.load(open('fresh.json')):
 if pr["title"]!=previous.get(pr["number"]):raise SystemExit(str(pr))
PY
