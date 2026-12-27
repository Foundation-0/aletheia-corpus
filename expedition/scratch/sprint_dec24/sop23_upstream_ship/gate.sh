set -euo pipefail
dir=$1
shift
for key in "$@"; do
  body="$dir/$key.md"
  title="$dir/$key.title.txt"
  for f in "$body" "$title"; do
    receipt=$(python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict "$f")
    echo "$receipt"
    grep -qF '0 failure(s), 0 warning(s)' <<<"$receipt"
    if grep -inE '—|–|&mdash;|/home/|PRQ-|Portal[ -]|SOP-|Track S|EXP-|KG-|CS-|LPI-|AUDIT-|#[68][0-9]{3}|swarm|worker|codex|gpt-|claude|devin|gemini|openai[^/]|savant|gh[pousr]_|github_pat_|AKIA[A-Z0-9]{16}|sk-[a-zA-Z0-9]{16}|[[:alnum:]]@|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|please |should be closed|once this ships|when this merges|if this one lands' "$f"; then exit 1; fi
  done
  test "$(grep -ci 'Automated posting' "$body")" = 1
  test "$(tail -n 1 "$body")" = '> Automated posting by agentic team with human oversight.'
  test "$(wc -l < "$title")" = 1
  aletheia sop12-check --reply-text "$(cat "$title" "$body")" --json | jq -e '.status=="CLEAR"' >/dev/null
done
