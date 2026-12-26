set -eu
cd "$HOME/.cache/aletheia-work/wave2c-erdos-107-160"
s="$HOME/Projects/expedition/scratch/erdos_portal/wave2c_107_160"
pat='LPI-|SOP-|STRIKE-|EXP-|P698|AUDIT-|wave2|/home/|/Users/|expedition/|Astra|Codex|Gemini|Anthropic|Claude|GPT|OpenAI|Co-Authored-By|__pycache__|\.pyc\b|gh[pousr]_[a-zA-Z0-9]{15,}|github_pat_|sk-[A-Za-z0-9_-]{16,}|BEGIN [A-Z ]*PRIVATE KEY|password=|secret='
if grep -irEn "$pat" erdos_107_160 "$s"/{body.md,title.txt}; then exit 1; fi
if git log -1 --format='%B'|grep -Ei "$pat"; then exit 1; fi
if find erdos_107_160 -print | grep -iE "$pat"; then exit 1; fi
if git diff HEAD^ HEAD --name-only |grep -v '^erdos_107_160/'; then exit 1; fi
test "$(git log -1 --format='%an <%ae>')" = "Ahraz Arifuddin <shahid@askaconsult.com>"
test -z "$(git status --porcelain)"
git diff HEAD^ HEAD --check
for run in plain opt warnings; do test "$(cat "$s/$run.rc")" = 0; cmp "$s/$run.json" erdos_107_160/ERDOS_107_160_CERT.json; done
jq -e 'all(.[]; .changedFiles == (.files|length) and all(.files[];.path|startswith("erdos_107_160/")|not))' "$s"/prepush.json
echo HYGIENE=PASS
