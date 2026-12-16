set -euo pipefail
export TMPDIR=$W/tmp
~/.local/bin/aletheia audit-check . --scripts verify.py controls.py mutations.py panel.py --strict-unseeded --safety-scan --timeout 120 --json | sed -e "s#$C#clone#g" -e "s#$W#work#g" > "$W/log/audit-$1.json"
"$P" -I -B -c 'import sys,json; from pathlib import Path; d=json.loads(Path(sys.argv[1]).read_bytes()); print(d["status"],d["summary"])' "$W/log/audit-$1.json"
