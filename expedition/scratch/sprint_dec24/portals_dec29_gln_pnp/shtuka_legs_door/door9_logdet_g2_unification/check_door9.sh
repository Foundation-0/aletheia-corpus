#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
cd -- "$(dirname -- "$0")"
work=$(mktemp -d "$PWD/.door9.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work"
module=LogDetG2ConeUnification
oracle=verify_door9_logdet_g2.py
run_checks() {
    echo "Door 9 | CPU | CUDA_VISIBLE_DEVICES empty | PYTHONDONTWRITEBYTECODE=1"
    sha256sum "$module.lean" "$oracle" check_door9.sh
    python3 --version
    python3 -I -B -W error - "$module.lean" "$oracle" <<'PY'
import ast
from pathlib import Path
import re
import sys
source = Path(sys.argv[1]).read_text(encoding='utf-8')
if re.findall(r'(?m)^import .*$', source) != ['import Init']:
    raise SystemExit("unexpected imports")
if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b', source):
    raise SystemExit("forbidden Lean declaration or placeholder")
tree = ast.parse(Path(sys.argv[2]).read_text(encoding='utf-8'))
for node in ast.walk(tree):
    if isinstance(node, ast.Assert) or isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise SystemExit("forbidden Python syntax")
    if isinstance(node, ast.ImportFrom) and node.module not in ('fractions','hashlib','itertools','math'):
        raise SystemExit("unexpected import")
    if isinstance(node, ast.Import):
        raise SystemExit("unexpected import style")
print("source hygiene PASS")
PY
    python3 -I -B "$oracle" > "$work/plain"
    python3 -I -O -B "$oracle" > "$work/optimized"
    python3 -I -B -W error "$oracle" > "$work/warnings"
    cmp "$work/plain" "$work/optimized"
    cmp "$work/plain" "$work/warnings"
    cat "$work/plain"
    echo "R4 byte comparison PASS 3/3"
    echo "plain = -I -B | optimized = -I -O -B | warnings = -I -B -W error"
    (cd "$work" && sha256sum plain optimized warnings)
    for version in 4.33.1 4.36.0; do
        local bin="$HOME/.elan/toolchains/leanprover--lean4---v$version/bin"
        if [[ ! -x "$bin/lean" && "$version" == 4.33.1 ]]; then
            echo "4.33.1 absent"
            continue
        fi
        (
          export PATH="$bin:$PATH" LEAN_PATH="$work/$version"
          mkdir "$LEAN_PATH"
          unset LEAN_SYSROOT
          "$bin/lean" --version
          echo "lean -DwarningAsError=true -o $module.olean $module.lean"
          "$bin/lean" -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$module.lean" |
            tee "$work/axioms-$version"
          python3 -I -B - "$module.lean" "$work/axioms-$version" <<'PY'
from pathlib import Path
import re
import sys
s = Path(sys.argv[1]).read_text(encoding="utf-8")
names = re.findall(r"^#print axioms (\S+)$", s, re.M)
if len(names) != len(set(names)) or len(names) != len(re.findall(r"^theorem ", s, re.M)):
    raise SystemExit("coverage mismatch")
rows = Path(sys.argv[2]).read_text(encoding="utf-8").splitlines()
if len(names) != len(rows):
    raise SystemExit("missing axiom audit output")
used = set()
for name, line in zip(names, rows, strict=True):
    if line == f"'{name}' does not depend on any axioms":
        continue
    m = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms: \[([^]]+)\]", line)
    if not m:
        raise SystemExit(line)
    used.update(m[1].split(", "))
if used - {"propext", "Quot.sound", "Classical.choice"}:
    raise SystemExit("unexpected axiom dependency")
print(f"Lean audit PASS {len(names)}/{len(names)} | allowed core dependencies only | custom axioms 0")
PY
          echo "leanchecker --fresh -v $module"
          "$bin/leanchecker" --fresh -v "$module"
          echo "Lean $version compile and fresh replay RC=0"
        )
    done
    echo "PASS | proofs and oracle | corrected diagonal rank and scalar normalization"
}
run_checks 2>&1 | tee "$work/receipt"
mv -- "$work/receipt" VERIFICATION.txt
