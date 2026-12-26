#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
DUO="$HOME/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-frontier"
LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
LEAN="$LEAN_SYSROOT/bin/lean"
CHECKER="$LEAN_SYSROOT/bin/leanchecker"

OUT="/tmp/lpi173_neon-erdos-open_olean"
cleanup() {
  rm -rf "$OUT"
}
trap cleanup EXIT
rm -rf "$OUT"
mkdir -p "$OUT"

echo "=== 1. Toolchain check ==="
"$LEAN" --version

echo "=== 2. Forbidden-token scan (including comments) ==="
LEAN_FILES=(
  UniformHyperelliptic.lean
  Erdos782.lean
  Erdos373.lean
  Erdos939.lean
  Erdos52.lean
)
if grep -niE '\b(sorry|admit|axiom|native_decide|unsafe)\b' "${LEAN_FILES[@]/#/$DIR/}"; then
  echo "FAIL: forbidden token detected"
  exit 1
fi
echo "PASS: 0 forbidden tokens across ${#LEAN_FILES[@]} Lean files"

echo "=== 3. Mirror read-only prebuilt oleans and compile required upstream + frontier deps ==="
PREBUILT="$BASE/.lake/build/lib/lean"
(cd "$PREBUILT" && find . -type d -exec mkdir -p "$OUT/{}" \; && \
  find . -type f -name "*.olean" -exec ln -sf "$PREBUILT/{}" "$OUT/{}" \;)

if [ -n "${DEPS_CACHE:-}" ] && [ -d "$DEPS_CACHE" ]; then
  echo "Reusing verified upstream dependency oleans from DEPS_CACHE (deliverables will be compiled fresh)"
  (cd "$DEPS_CACHE" && find . -type d -exec mkdir -p "$OUT/{}" \; && \
    find . -type f -name "*.olean" ! -name "UniformHyperelliptic.olean" ! -name "Erdos782.olean" ! -name "Erdos373.olean" ! -name "Erdos939.olean" ! -name "Erdos52.olean" -exec ln -sf "$DEPS_CACHE/{}" "$OUT/{}" \;)
fi

PKG_PATHS=$(printf '%s:' "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$OUT:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"

# Compile missing upstream dependencies in topological order (read-only against $BASE)
python3 -I -B - "$BASE/src" "$OUT" "$LEAN" <<'PYEOF'
import os, re, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

src_root = Path(sys.argv[1])
out_root = Path(sys.argv[2])
lean_bin = sys.argv[3]

roots = [
    "Theorems.Bridge.SmallRadical",
    "New.GeneralType.UniformBounds.Points",
    "Lib.Curve.PlaneModel.Genus",
    "Lib.Pluricanonical.Curve",
]

imp_re = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)

def mod_to_src(m: str) -> Path:
    return src_root / (m.replace(".", "/") + ".lean")

def mod_to_olean(m: str) -> Path:
    return out_root / (m.replace(".", "/") + ".olean")

needed: dict[str, set[str]] = {}
stack = list(roots)
seen = set()
while stack:
    m = stack.pop()
    if m in seen:
        continue
    seen.add(m)
    if mod_to_olean(m).exists():
        continue
    src = mod_to_src(m)
    if not src.exists():
        continue
    imps = imp_re.findall(src.read_text())
    deps = set()
    for d in imps:
        if mod_to_src(d).exists() and not mod_to_olean(d).exists():
            deps.add(d)
            stack.append(d)
    needed[m] = deps

print(f"Building {len(needed)} missing upstream modules into {out_root}...")

def build_one(m: str) -> None:
    out_p = mod_to_olean(m)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    res = subprocess.run([lean_bin, "-o", str(out_p), str(mod_to_src(m))], capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Failed building {m}:\n{res.stdout}\n{res.stderr}")

built = set()
while len(built) < len(needed):
    wave = sorted(m for m, deps in needed.items() if m not in built and deps.issubset(built))
    if not wave:
        raise RuntimeError("Dependency cycle in upstream modules")
    with ThreadPoolExecutor(max_workers=4) as ex:
        list(ex.map(build_one, wave))
    built.update(wave)
print(f"PASS: built {len(built)} upstream modules cleanly")
PYEOF

# Compile frontier modules needed by Erdos939 and Erdos52 (if not already present)
for mod in AffineRefinement GenericHyperplaneJacobian AffineExpansion GenericManyTermAbc ShiftedProducts IteratedShiftedProducts PolynomialExpansion; do
  if [ ! -e "$OUT/$mod.olean" ]; then
    "$LEAN" -o "$OUT/$mod.olean" "$DUO/$mod.lean"
  fi
done
echo "PASS: frontier dependency modules ready"

echo "=== 4. Compile all 5 deliverable modules with -DwarningAsError=true ==="
for mod in UniformHyperelliptic Erdos782 Erdos373 Erdos939 Erdos52; do
  echo "Compiling $mod.lean ..."
  "$LEAN" -DwarningAsError=true -o "$OUT/$mod.olean" "$DIR/$mod.lean"
done
echo "PASS: all 5 modules compiled with 0 errors and 0 warnings"

echo "=== 5. Independent kernel replay via leanchecker -v ==="
for mod in UniformHyperelliptic Erdos782 Erdos373 Erdos939 Erdos52; do
  "$CHECKER" -v "$mod"
done
echo "PASS: leanchecker -v replayed all 5 modules (exit 0)"

echo "=== 6. Exhaustive #print axioms audit ==="
AXIOM_OUT=$("$LEAN" --stdin <<'LEOF'
import UniformHyperelliptic
import Erdos782
import Erdos373
import Erdos939
import Erdos52

#print axioms PostAbcErdos.uniform_superelliptic_encard_le
#print axioms PostAbcErdos.uniform_hyperelliptic_five_encard_le
#print axioms Erdos782.card_five_shift_squares_le
#print axioms Erdos782.quasiProgression_squares_length_le
#print axioms Erdos782.not_erdos_782_parts_i
#print axioms Erdos782.exists_strictMono_subset_sums
#print axioms Erdos782.hilbertCube_squares_dim_le
#print axioms Erdos782.not_erdos_782_parts_ii
#print axioms Erdos782.containsQuasiProgression_squares_three
#print axioms Erdos782.containsQuasiProgression_squares_four
#print axioms Erdos782.hilbertCube_squares_dim_two
#print axioms Erdos782.hilbertCube_squares_dim_three
#print axioms Erdos373.exists_bound_fst_mem_S
#print axioms Erdos373.erdos_373
#print axioms Erdos373.classical_solutions_mem_S
#print axioms Erdos373.relaxed_threshold_infinite
#print axioms Erdos939.radical_pow_dvd_of_full
#print axioms Erdos939.Full.mul
#print axioms Erdos939.full_prod
#print axioms Erdos939.erdos_939_four_finite
#print axioms Erdos939.erdos_939_generic_finite
#print axioms Erdos939.erdos_939_five_generic_finite
#print axioms Erdos939.cambie_r5_witness
#print axioms Erdos939.nitaj_r3_witness
#print axioms Erdos939.sixFamilySet_mem
#print axioms Erdos939.erdos_939_six_infinite
#print axioms Erdos939.erdos_939_six_family_has_relation_size_7
#print axioms Erdos52.erdos_52
#print axioms Erdos52.erdos_52_iterated_int
#print axioms Erdos52.erdos_52_iterated_shifted_int
#print axioms Erdos52.erdos_52_polynomial_image_int
#print axioms Erdos52.ap_sumset_linear
#print axioms Erdos52.gp_pow_linear
#print axioms Erdos52.gp_shift_zero_obstruction
LEOF
)
printf '%s\n' "$AXIOM_OUT"
python3 -I -B - "$AXIOM_OUT" <<'PYEOF'
import re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [l.strip() for l in sys.argv[1].splitlines() if l.strip()]
if len(lines) != 34:
    raise RuntimeError(f"Expected 34 axiom lines, got {len(lines)}")
for line in lines:
    if "does not depend on any axioms" in line:
        continue
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
    if not m:
        raise RuntimeError(f"Unparseable axiom line: {line}")
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        raise RuntimeError(f"Forbidden axioms {bad} in: {line}")
print(f"PASS: all {len(lines)} public theorems depend ONLY on subset of {sorted(allowed)}")
PYEOF

echo "=== 7. Exact-Q Python oracle 3x R4 + AST audit ==="
python3 -I -B - "$DIR/oracle_erdos_open.py" <<'PYEOF'
import ast, pathlib, sys
tree = ast.parse(pathlib.Path(sys.argv[1]).read_text())
asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
float_calls = [n for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "float"]
if asserts or floats or float_calls:
    raise RuntimeError(f"AST violation: asserts={len(asserts)} floats={len(floats)} float_calls={len(float_calls)}")
print("PASS: oracle AST has 0 bare asserts, 0 floats")
PYEOF
O1=$(python3 -I -B "$DIR/oracle_erdos_open.py")
O2=$(python3 -I -O -B "$DIR/oracle_erdos_open.py")
O3=$(python3 -I -B -W error "$DIR/oracle_erdos_open.py")
if [ "$O1" != "$O2" ] || [ "$O1" != "$O3" ]; then
  echo "FAIL: oracle 3x R4 output mismatch"
  exit 1
fi
printf '%s\n' "$O1"
echo "PASS: oracle 3x R4 byte-identical"

echo "=== 8. SHA-256 receipts ==="
(cd "$DIR" && sha256sum UniformHyperelliptic.lean Erdos782.lean Erdos373.lean Erdos939.lean Erdos52.lean oracle_erdos_open.py HEADLINER_ENTRIES.json)
echo "=== ALL VERIFICATION GATES PASSED ==="
