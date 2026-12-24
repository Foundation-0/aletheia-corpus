#!/usr/bin/env bash
# Clean-room verification of all 3 original Lean 4.36.0 modules + 3x R4 Python oracle.
# Usage: ./verify_all.sh >verify_all.log 2>&1
set -euo pipefail
cd "$(dirname "$0")"

BASE=$(cd ../../portal_lsernau_abc_lean/repo && pwd)
DUO=$(cd ../../lpi171_neon_astra_collab/duo-frontier && pwd)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
PKG_PATHS=$(printf '%s:' "$BASE"/.lake/packages/*/.lake/build/lib/lean)

base_mods=(AffineRefinement AffineExpansion ShiftedProducts IteratedShiftedProducts
           PolynomialExpansion GenericHyperplaneJacobian GenericManyTermAbc
           GenericFermatCatalan FrontierNegativeControls)
new_mods=(SharpIteratedExpansion StratifiedSubspaceDescent MobiusCrossRatioRigidity)
new_sources=("${new_mods[@]/%/.lean}")

OUT=/tmp/lpi173_neon-mobius-subspace_olean
rm -rf "$OUT"
mkdir -m 700 "$OUT"
cleanup() {
  rm -rf "$OUT"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"

"$LEAN_SYSROOT/bin/lean" --version
printf 'Upstream abc-lean revision: %s\n' "$(git -C "$BASE" rev-parse HEAD)"
printf 'Clean output directory: %s\n' "$OUT"

sha256sum "${new_sources[@]}" oracle_neon_mobius_subspace.py verify_all.sh >"$OUT/initial.sha256"

# 1. Forbidden-token scan & theorem inventory across all 3 NEW modules (including comments)
python3 -I -B - "$OUT" "${new_sources[@]}" <<'PY'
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

# 2. Build prerequisite duo-frontier oleans into ephemeral $OUT
(
  cd "$DUO"
  for mod in "${base_mods[@]}"; do
    "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o "$OUT/$mod.olean" "$mod.lean" >/dev/null
  done
)
echo "PASS compiled ${#base_mods[@]} prerequisite base modules into $OUT"

# 3. Compile with -DwarningAsError=true and kernel-replay via leanchecker -v on ALL 3 NEW modules
for mod in "${new_mods[@]}"; do
  echo "lean -DwarningAsError=true -o $OUT/$mod.olean $mod.lean"
  "$LEAN_SYSROOT/bin/lean" -DwarningAsError=true -o "$OUT/$mod.olean" "$mod.lean"
  echo "leanchecker -v $mod"
  "$LEAN_SYSROOT/bin/leanchecker" -v "$mod"
  echo "PASS replay $mod"
done

# 4. Full #print axioms audit matching every public theorem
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
text = (out / "receipts").read_text()
pos = 0
pattern = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*",
    re.DOTALL,
)
for m in pattern.finditer(text):
    if m.start() != pos:
        raise RuntimeError(f"Unexpected Lean output: {text[pos:m.start()]!r}")
    pos = m.end()
    axioms = {a.strip() for a in m[2].split(",") if a.strip()} if m[2] else set()
    extra = axioms - allowed
    if extra:
        raise RuntimeError(f"Unexpected axioms for {m[1]}: {extra}")
    seen.append(m[1])
if pos != len(text):
    raise RuntimeError(f"Trailing unexpected Lean output: {text[pos:]!r}")
if sorted(seen) != sorted(expected):
    raise RuntimeError("Axiom receipts do not match the theorem inventory")
print(f"PASS {len(seen)} public theorems. Allowed axioms only: {', '.join(sorted(allowed))}")
PY

# 5. Independent exact-Q Python oracle: AST audit (0 bare asserts, 0 floats) + 3x R4 run
python3 -I -B - oracle_neon_mobius_subspace.py <<'PY'
import ast
from pathlib import Path
import sys

src = Path(sys.argv[1]).read_text()
tree = ast.parse(src)
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        raise RuntimeError(f"Bare assert found at line {node.lineno}")
    if isinstance(node, ast.Constant) and isinstance(node.value, float):
        raise RuntimeError(f"Float literal found at line {node.lineno}")
    if isinstance(node, ast.Name) and node.id == "float":
        raise RuntimeError(f"float() reference found at line {node.lineno}")
print("PASS oracle AST audit: ZERO_BARE_ASSERTS, ZERO_FLOATS")
PY

out1=$(python3 -I -B oracle_neon_mobius_subspace.py)
out2=$(python3 -I -O -B oracle_neon_mobius_subspace.py)
out3=$(python3 -I -B -W error oracle_neon_mobius_subspace.py)
if [ "$out1" != "$out2" ] || [ "$out1" != "$out3" ]; then
  echo "Oracle output mismatch across 3x R4 modes!" >&2
  exit 1
fi
echo "PASS 3x R4 exact-Q oracle (byte-identical): $out1"

sha256sum --check --quiet "$OUT/initial.sha256"
echo "PASS ${#new_mods[@]} original modules compiled, kernel-replayed, and audited"
echo 'SHA-256'
sha256sum "${new_sources[@]}" oracle_neon_mobius_subspace.py verify_all.sh
