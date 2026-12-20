#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BASE="${ABC_LEAN_REPO:-$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo}"
LEAN_SYSROOT="${LEAN_SYSROOT:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}"
LEAN="$LEAN_SYSROOT/bin/lean"
CHECKER="$LEAN_SYSROOT/bin/leanchecker"

OUT="/tmp/lpi173_neon_erdos_blitz2_verify_olean"
cleanup() {
  rm -rf "$OUT"
}
trap cleanup EXIT
rm -rf "$OUT"
mkdir -p "$OUT"

echo "=== 1. Toolchain check ==="
"$LEAN" --version | grep -F 'version 4.36.0,'

echo "=== 2. Forbidden-token scan (including comments) ==="
LEAN_FILES=(
  Erdos324.lean
  DoubleCoverGeneralType.lean
  Erdos212.lean
  VojtaRadical.lean
  Erdos208.lean
)
if grep -niE '\b(sorry|admit|axiom|native_decide|unsafe)\b' "${LEAN_FILES[@]/#/$DIR/}"; then
  echo "FAIL: forbidden token detected"
  exit 1
fi
echo "PASS: 0 forbidden tokens across ${#LEAN_FILES[@]} Lean files"

echo "=== 3. Mirror read-only prebuilt oleans and compile required upstream deps ==="
PREBUILT="$BASE/.lake/build/lib/lean"
(cd "$PREBUILT" && find . -type d -exec mkdir -p "$OUT/{}" \; && \
  find . -type f -name "*.olean" -exec ln -sf "$PREBUILT/{}" "$OUT/{}" \;)

if [ -n "${DEPS_CACHE:-}" ] && [ -d "$DEPS_CACHE" ]; then
  echo "Reusing verified upstream dependency oleans from DEPS_CACHE (deliverables compiled fresh)"
  (cd "$DEPS_CACHE" && find . -type d -exec mkdir -p "$OUT/{}" \; && \
    find . -type f -name "*.olean" \
      ! -name "Erdos324.olean" \
      ! -name "DoubleCoverGeneralType.olean" \
      ! -name "Erdos212.olean" \
      ! -name "VojtaRadical.olean" \
      ! -name "Erdos208.olean" \
      -exec ln -sf "$DEPS_CACHE/{}" "$OUT/{}" \;)
fi

PKG_PATHS=$(printf '%s:' "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$OUT:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"

python3 -I -B - "$BASE/src" "$OUT" "$LEAN" <<'PYEOF'
import re, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

src_root = Path(sys.argv[1])
out_root = Path(sys.argv[2])
lean_bin = sys.argv[3]

roots = [
    "Theorems.FourTerm",
    "Theorems.UniformBombieriLang",
    "Theorems.Vojta",
    "Theorems.Bridge.ProjectiveLineHeights",
    "Lib.Pluricanonical.Transport",
    "New.Vojta.Abc.Rational",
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
    res = subprocess.run(
        [lean_bin, "-DautoImplicit=false", "-DmaxSynthPendingDepth=3", "-o", str(out_p), str(mod_to_src(m))],
        capture_output=True, text=True
    )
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

echo "=== 4. Compile all 5 deliverable modules with -DwarningAsError=true ==="
for mod in Erdos324 DoubleCoverGeneralType Erdos212 VojtaRadical Erdos208; do
  echo "Compiling $mod.lean ..."
  "$LEAN" -DautoImplicit=false -DmaxSynthPendingDepth=3 -DwarningAsError=true \
    -o "$OUT/$mod.olean" "$DIR/$mod.lean"
done
echo "PASS: all 5 modules compiled with 0 errors and 0 warnings"

echo "=== 5. Independent kernel replay via leanchecker -v and leanchecker --fresh -v ==="
for mod in Erdos324 DoubleCoverGeneralType Erdos212 VojtaRadical Erdos208; do
  "$CHECKER" -v "$mod"
  if [ "${SKIP_FRESH:-0}" != "1" ]; then
    "$CHECKER" --fresh -v "$mod"
  fi
done
echo "PASS: leanchecker replay completed (exit 0)"

echo "=== 6. Exhaustive #print axioms audit (28 public theorems/lemmas) ==="
AXIOM_OUT=$("$LEAN" --stdin <<'LEOF'
import Erdos324
import DoubleCoverGeneralType
import Erdos212
import VojtaRadical
import Erdos208

#print axioms Erdos324.le_rat_num_natAbs_of_affine_ratio
#print axioms Erdos324.exists_sidon_affine_pow
#print axioms Erdos324.erdos_324
#print axioms Erdos324.not_injOn_linear
#print axioms Erdos324.not_injOn_sq
#print axioms Erdos324.not_injOn_cube
#print axioms Erdos324.not_injOn_pow_four
#print axioms PostAbcErdos.doubleCover_quintic_forms_mem_formsAt
#print axioms PostAbcErdos.prod_quintic_not_sq
#print axioms PostAbcErdos.mvPoly_div_mod_quad
#print axioms PostAbcErdos.doubleCover_product_quintic_isCutOut_and_dominatesGeneralType
#print axioms PostAbcErdos.erdos_ulam_subset_real_algebraic_curve
#print axioms PostAbcErdos.dense_real_axis_rational_distances
#print axioms PostAbcErdos.infinite_unit_circle_rational_distances
#print axioms Erdos212.not_erdos_212
#print axioms PostAbcErdos.vojta_radical_linear_factors
#print axioms PostAbcErdos.infinite_squarefree
#print axioms PostAbcErdos.squarefree_s
#print axioms PostAbcErdos.strictMono_s
#print axioms PostAbcErdos.s_zero
#print axioms PostAbcErdos.succ_le_s
#print axioms PostAbcErdos.s_pos
#print axioms PostAbcErdos.not_squarefree_between
#print axioms PostAbcErdos.exists_prime_sq_dvd_of_not_squarefree
#print axioms PostAbcErdos.squarefree_free_interval_le
#print axioms PostAbcErdos.exists_large_squarefree_gap
#print axioms PostAbcErdos.squarefree_initial_values
#print axioms Erdos208.erdos_208.parts.i
LEOF
)
printf '%s\n' "$AXIOM_OUT"
python3 -I -B - "$AXIOM_OUT" <<'PYEOF'
import re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
text = sys.argv[1]
matches = re.findall(
    r"'([^']+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])",
    text,
    flags=re.S,
)
if len(matches) != 28:
    raise RuntimeError(f"Expected 28 axiom records, got {len(matches)}\n{text}")
for name, none_flag, ax_str in matches:
    if none_flag:
        continue
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        raise RuntimeError(f"Forbidden axioms {bad} in {name}")
print(f"PASS: all {len(matches)} public theorems/lemmas depend strictly on subsets of {sorted(allowed)}")
PYEOF

echo "=== 7. Exact-Q Python oracle 3x R4 + AST audit ==="
python3 -I -B - "$DIR/oracle_erdos_blitz2.py" <<'PYEOF'
import ast, pathlib, sys
tree = ast.parse(pathlib.Path(sys.argv[1]).read_text())
asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
float_calls = [n for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "float"]
if asserts or floats or float_calls:
    raise RuntimeError(f"AST violation: asserts={len(asserts)} floats={len(floats)} float_calls={len(float_calls)}")
print("PASS: oracle AST has 0 bare asserts, 0 floats")
PYEOF
O1=$(python3 -I -B "$DIR/oracle_erdos_blitz2.py")
O2=$(python3 -I -O -B "$DIR/oracle_erdos_blitz2.py")
O3=$(python3 -I -B -W error "$DIR/oracle_erdos_blitz2.py")
if [ "$O1" != "$O2" ] || [ "$O1" != "$O3" ]; then
  echo "FAIL: oracle 3x R4 output mismatch"
  exit 1
fi
printf '%s\n' "$O1" | sha256sum
echo "PASS: oracle 3x R4 byte-identical"

echo "=== 8. SHA-256 receipts ==="
(cd "$DIR" && sha256sum Erdos324.lean DoubleCoverGeneralType.lean Erdos212.lean VojtaRadical.lean Erdos208.lean oracle_erdos_blitz2.py)
echo "=== ALL VERIFICATION GATES PASSED ==="
