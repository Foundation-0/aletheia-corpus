set -euo pipefail
export TMPDIR="$S"
sha256sum -c SHA256SUMS
python3 -I -B "$S/modes.py" "$1" | tee "$S/$1-rss.log"
"$HOME/.local/bin/aletheia" audit-check . --safety-scan --scripts verify.py oracle.py mutations.py --timeout 100 | tee "$S/$1-audit.log"
grep -q 'status=PASS' "$S/$1-audit.log"
grep -q 'safety_findings_count: 0' "$S/$1-audit.log"
grep -q 'r4_scripts_passed: 3' "$S/$1-audit.log"
sha256sum -c SHA256SUMS
