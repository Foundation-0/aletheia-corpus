#!/usr/bin/env bash
set -uo pipefail
REPO="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
OUT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/LOCAL_LEAN_VERIFY_RECEIPT.md"
LOG="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/local_verify_build.log"
cd "$REPO"

{
  echo "# Local Zero-Trust Lean 4.36.0 Verification Receipt — lsernau/abc-lean @ $(git rev-parse --short HEAD)"
  echo "- Timestamp UTC: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "- Toolchain: $(cat lean-toolchain)"
  echo "- Lean binary: $(lake env lean --version | head -n 1)"
  echo ""
} > "$OUT"

run_target() {
  local target="$1"
  local t0=$(date +%s)
  echo "=== [$(date -u +%H:%M:%SZ)] lake build $target ===" >> "$LOG"
  lake build "$target" >> "$LOG" 2>&1
  local rc=$?
  local dt=$(( $(date +%s) - t0 ))
  echo "- \`lake build $target\`: rc=$rc (${dt}s)" >> "$OUT"
  return $rc
}

run_target "Statements" || true
run_target "Theorems.Abc" || true
run_target "Theorems.Riemann" || true
run_target "Theorems.SumProduct" || true

# Independent #print axioms check on built flagship theorems
cat << 'LEAN' > /tmp/check_abc_axioms_62790.lean
import Theorems.Abc
import Theorems.Riemann
import Theorems.SumProduct

#print axioms Theorems.abc
#print axioms Theorems.abc_explicit
#print axioms Theorems.abc_finite
#print axioms Theorems.riemannHypothesis
#print axioms Theorems.generalizedRiemannHypothesis
#print axioms Theorems.erdos_szemeredi
LEAN

echo "" >> "$OUT"
echo "## Independent \`#print axioms\` Output" >> "$OUT"
echo '```' >> "$OUT"
lake env lean /tmp/check_abc_axioms_62790.lean >> "$OUT" 2>&1 || echo "AXIOM_CHECK_RC=$?" >> "$OUT"
echo '```' >> "$OUT"
rm -f /tmp/check_abc_axioms_62790.lean

# Independent kernel verification with leanchecker --fresh
echo "" >> "$OUT"
echo "## Independent \`leanchecker --fresh\` Output" >> "$OUT"
for mod in Theorems.Abc Theorems.Riemann Theorems.SumProduct; do
  t0=$(date +%s)
  lc_out=$(lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh "$mod" 2>&1)
  lc_rc=$?
  dt=$(( $(date +%s) - t0 ))
  echo "- \`leanchecker --fresh $mod\`: rc=$lc_rc (${dt}s) | ${lc_out:0:200}" >> "$OUT"
done

echo "DONE"
