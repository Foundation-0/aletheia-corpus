set -euo pipefail
A="$PWD/scratch/physics_offensive/wave2_gravity_sabra"
C="$HOME/.cache/aletheia-work/wave2-gravity-sabra"
export PYTHONDONTWRITEBYTECODE=1
for repo in gravity fractals; do
  if test "$repo" = gravity; then d=studies/aest-inertia-trichotomy; else d=studies/sabra-2adic-valuation; fi
  cd "$C/$repo/$d"
  sha256sum ANALYSIS.md CERT.json FUTURE_BACK_UNLOCKS.md README.md verify.py > SHA256SUMS
  sha256sum -c SHA256SUMS
  python3 -I -B verify.py > "$A/$repo.normal"
  python3 -I -O -B verify.py > "$A/$repo.optimised"
  python3 -I -B -W error verify.py > "$A/$repo.warnings"
  for mode in normal optimised warnings; do cmp CERT.json "$A/$repo.$mode"; done
  sha256sum CERT.json
  aletheia audit-check . --scripts verify.py --safety-scan --include-host-hygiene --json > "$A/$repo.audit.json"
  python3 -I -B - "$A" "$repo" <<'PY'
from pathlib import Path
import json,sys,re
a=Path(sys.argv[1])
r=sys.argv[2]
cert=json.load(open('CERT.json'))
audit=json.loads((a/(r+'.audit.json')).read_text())
if not audit['passed'] or audit['summary']['r4_scripts_passed']!=1 or cert['total']!=sum(cert['checks'].values()): raise SystemExit("audit")
if {p.name for p in Path('.').iterdir()}!={"verify.py","CERT.json","SHA256SUMS","FUTURE_BACK_UNLOCKS.md","ANALYSIS.md","README.md"}: raise SystemExit("files")
pattern=r'(?i)(?:/(?:home|Users|tmp|mnt|root)/|shahid|askaconsult|ahrazzle|aletheia|gpt[-_ ]?\d|vendor|openai|anthropic|gemini|codex|claude|qwen|nvidia|huggingface|savant|wave-?2|co-authored-by|\b(?:SOP|LPI|WALL|AUDIT|STRIKE|R4|G|F)-\d|\b(?:WALL-GRAV|apros|EXP-PHYS|U-[1-5]|CS-\d+)|gh[pousr]_[0-9A-Za-z]{8}|BEGIN .*PRIVATE KEY|sk-[a-zA-Z0-9]{16})'
for path in [*Path('.').iterdir(),a/(r+'.title'),a/(r+'.body.md')]:
 data=path.read_text()
 m=re.search(pattern,data)
 if m:raise SystemExit(f'{path} {m.group()}')
 if path.suffix=='.md':
  for ref in re.findall(r'\]\(([^)]+)\)',data):
   if not ref.startswith('https://') and not Path(ref.split('#')[0]).is_file():raise SystemExit(f'{path} {ref}')
  if data.count('$')%2:raise SystemExit(f'unmatched math {path}')
print(r,cert['total'],'R4_PARITY=PASS HYGIENE_SCAN=PASS')
PY
  cd "$C/$repo"
  git add -- "$d"
  git diff --cached --check
  git diff --cached --stat
  test "$(git diff --cached --name-only | wc -l)" -eq 6
  test "$(git diff --cached --diff-filter=A --name-only -- "$d" | wc -l)" -eq 6
  test -z "$(find . -name __pycache__ -print -quit)"
done
