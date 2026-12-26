set -euo pipefail
for repo in physics0 continuum; do
  if [ "$repo" = physics0 ]; then
    path=studies/darboux-ising-exact
    jq -r '.[] | select(.number==23) | .files[].path' "$A/physics0-prs.json" > "$A/physics0-sibling-paths"
    sibling="$A/physics0-sibling-paths"
  else
    path=studies/leech-niven-covering-defect
    sibling="$A/sibling-paths"
  fi
  cd "$W/$repo/$path"
  sha256sum ANALYSIS.md CERT.json FUTURE_BACK_UNLOCKS.md README.md verify.py >SHA256SUMS
  sha256sum -c SHA256SUMS
  python3 -I -B verify.py >"$A/$repo-normal"
  python3 -I -O -B verify.py >"$A/$repo-optim"
  python3 -I -B -W error verify.py >"$A/$repo-warnings"
  python3 -I -O -B -W error verify.py >"$A/$repo-both"
  for mode in normal optim warnings both; do
    cmp -s CERT.json "$A/$repo-$mode"
  done
  sha256sum "$A/$repo-"{normal,optim,warnings,both} CERT.json
  test -z "$(find . -name __pycache__)"
  if grep -inEr '(/home/|/Users/|/tmp/|/root/|Co-Authored-By|OpenAI|Anthropic|Google|Gemini|ChatGPT|Claude|codex|savant|wave.?2|aletheia|apros|LPI-|SOP-|WALL-|(^|[^A-Za-z0-9])[PC]-[1-4]([^A-Za-z0-9]|$)|PR #|[[:space:]]+$)' . "$A/$repo-body.md"; then exit 1; fi
  aletheia audit-check "$PWD" --scripts verify.py --safety-scan --include-host-hygiene --json >"$A/$repo-audit.json"
  jq -e '.passed and (.summary.files_scanned == 6) and (.summary.r4_scripts_passed == 1)' "$A/$repo-audit.json"
  cd "$W/$repo"
  git add -- "$path"
  git diff --cached --check
  git diff --cached --name-only > "$A/$repo-changes"
  git diff --cached --stat
  test "$(wc -l < "$A/$repo-changes")" -eq 6
  test -s "$sibling"
  test -z "$(comm -12 <(sort "$A/$repo-changes") <(sort "$sibling"))"
  test "$(grep -c "^$path/" "$A/$repo-changes")" -eq 6
  test -z "$(git diff --name-only)"
  echo "$repo PASS"
done
