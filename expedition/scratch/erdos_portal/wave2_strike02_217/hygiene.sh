set -eu
cd "$HOME/.cache/aletheia-work/wave2-erdos-217"
w="$HOME/Projects/expedition/scratch/erdos_portal/wave2_strike02_217"
pat='LPI-|SOP-|STRIKE-|EXP-|CS-|P698|P702|AUDIT-|Wave |K-(0[6-9]|1[0-5])|/home/|/Users/|\.gemini/|expedition/|Astra|Codex|Gemini|Neon|Claude|GPT|OpenAI|Co-Authored-By|__pycache__|\.pyc\b|weights|gh[pousr]_[a-zA-Z0-9]{15,}|github_pat_|sk-[A-Za-z0-9_-]{16,}|BEGIN [A-Z ]*PRIVATE KEY|AKIA[A-Z0-9]{16}|password=|secret='
if grep -irEn "$pat" studies/erdos_217 "$w"/{body.md,title.txt}; then exit 1; fi
if find studies/erdos_217 -print | grep -iE "$pat"; then exit 1; fi
if git diff --cached --name-only |grep -v '^studies/erdos_217/'; then exit 1; fi
git diff --cached --check
echo HYGIENE=PASS
