set -euo pipefail
"$HOME/.local/bin/aletheia" audit-check . --safety-scan --scripts "$1" test_mutants.py | grep -v 'target: ' | tee "$s/$2-audit.log"
grep -q 'status=PASS' "$s/$2-audit.log"
grep -q 'safety_findings_count: 0' "$s/$2-audit.log"
grep -q 'r4_scripts_passed: 2' "$s/$2-audit.log"
sha256sum -c SHA256SUMS
