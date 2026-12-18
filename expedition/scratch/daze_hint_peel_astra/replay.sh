#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export PYCACHE=0
exec > >(tee verification.log) 2>&1
python3 --version
lean --version
sha256sum -c test-design.sha256
sha256sum DazeHintOperators.lean verify_daze_hint.py
python3 -I -B verify_daze_hint.py > python-basic.log
echo 'python3 -I -B RC=0'
python3 -I -O -B verify_daze_hint.py > python-opt.log
echo 'python3 -I -O -B RC=0'
python3 -I -B -W error verify_daze_hint.py > python-werror.log
echo 'python3 -I -B -W error RC=0'
cmp python-basic.log python-opt.log
cmp python-basic.log python-werror.log
cat python-basic.log
sha256sum python-*.log
test -z "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print -quit)"
echo 'R4 parity 3/3, PYCACHE=0'
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe' DazeHintOperators.lean; then exit 1; fi
lake build 2>&1 | tee build.log
echo 'lake build RC=0'
awk 'BEGIN { print "import DazeHintOperators" } /^namespace / {ns=$2} /^theorem / {print "#print axioms "ns"."$2}' DazeHintOperators.lean > Audit.lean
lake env lean Audit.lean > axioms.log
python3 -I -B - <<'PY'
import re
from pathlib import Path
audit = Path("Audit.lean").read_text().splitlines()[1:]
log = Path("axioms.log").read_text()
names = [line.split()[-1] for line in audit]
if not names or len(names) != len(set(names)):
    raise RuntimeError("missing or repeated declarations")
for name in names:
    m = re.search("'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
    if not m:
        raise RuntimeError("unreported theorem " + name)
    if m[1] and set(re.split(r",\s*",m[1])) - {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError(m[0])
print("axioms audited", len(names), "standard subset only, sorry=0")
PY
echo 'lake env "$HOME/.local/bin/leanchecker" --fresh DazeHintOperators'
lake env "$HOME/.local/bin/leanchecker" --fresh DazeHintOperators 2>&1 | tee checker.log
echo 'leanchecker --fresh RC=0'
