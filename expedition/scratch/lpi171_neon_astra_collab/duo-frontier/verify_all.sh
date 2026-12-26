#!/usr/bin/env bash
# Usage: ./verify_all.sh >verify_all_final.log 2>&1
set -euo pipefail
cd "$(dirname "$0")"
BASE=$(cd ../../portal_lsernau_abc_lean/repo && pwd)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
PKG_PATHS=$(printf '%s:' "$BASE"/.lake/packages/*/.lake/build/lib/lean)
modules=(AffineRefinement AffineExpansion ShiftedProducts IteratedShiftedProducts
         PolynomialExpansion GenericHyperplaneJacobian GenericManyTermAbc
         GenericFermatCatalan FrontierNegativeControls)
sources=("${modules[@]/%/.lean}")
OUT=/tmp/lpi171_duo-frontier_olean
# Never reuse a previous build or remove another run's directory.
mkdir -m 700 "$OUT"
cleanup() {
  find "$OUT" -mindepth 1 -maxdepth 1 -type f -delete
  rmdir "$OUT"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/lean" --version
printf 'Arithmetic revision %s\n' "$(git -C "$BASE" rev-parse HEAD)"
printf 'Clean output directory %s\n' "$OUT"
sha256sum "${sources[@]}" verify_all.sh >"$OUT/initial.sha256"

# Each source uses explicit namespace/end pairs and unindented theorem headers.
# Also audit public theorems in the original affine modules without inline prints.
python3 -I -B - "$OUT" "${sources[@]}" <<'PY'
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
sources = list(map(Path, sys.argv[2:]))
names = []
tokens = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")
for source in sources:
    scope = []
    start = len(names)
    for line_no, line in enumerate(source.read_text().splitlines(), 1):
        match = tokens.search(line)
        if match:
            raise RuntimeError(f"{source}:{line_no} forbidden token {match[0]}")
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif line.startswith("end ") and scope and scope[-1] == line.split()[1]:
            scope.pop()
        elif line.startswith("theorem "):
            names.append(".".join([*scope, line.split()[1]]))
    if scope or len(names) == start:
        raise RuntimeError(f"Review scope or theorem headers in {source}")
    print(f"{source}  public theorems={len(names)-start}  forbidden tokens=0")
if len(names) != len(set(names)):
    raise RuntimeError("Repeated theorem names")
print("PASS forbidden-token scan (includes comments): sorry admit axiom native_decide unsafe")
(out / "names").write_text("\n".join(names) + "\n")
probe = [f"import {s.stem}" for s in sources] + [f"#print axioms {n}" for n in names]
(out / "Audit.lean").write_text("\n".join(probe) + "\n")
PY

for mod in "${modules[@]}"; do
  echo "lean -DwarningAsError=true -o $OUT/$mod.olean $mod.lean"
  "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o "$OUT/$mod.olean" "$mod.lean"
  echo "leanchecker -v $mod"
  "$LEAN_SYSROOT/bin/leanchecker" -v "$mod"
  echo "PASS replay $mod"
done

echo 'Full public theorem audit via #print axioms'
"$LEAN_SYSROOT/bin/lean" -DwarningAsError=true --stdin <"$OUT/Audit.lean" | tee "$OUT/receipts"
python3 -I -B - "$OUT" <<'PY'
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
expected = (out / "names").read_text().splitlines()
seen = []
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in (out / "receipts").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    if not m:
        raise RuntimeError(f"Unexpected Lean output {line}")
    extra = set(m[2].split(", ")) - allowed if m[2] else set()
    if extra:
        raise RuntimeError(f"Unexpected axioms for {m[1]}: {extra}")
    seen.append(m[1])
if sorted(seen) != sorted(expected):
    raise RuntimeError("Axiom receipts do not match the theorem inventory")
print(f"PASS {len(seen)} public theorems. Allowed axioms only: {', '.join(sorted(allowed))}")
PY
sha256sum --check --quiet "$OUT/initial.sha256"
echo "PASS ${#modules[@]} modules compiled and kernel-replayed"
echo 'SHA-256'
sha256sum "${sources[@]}" oracle_duo_frontier.py verify_all.sh
