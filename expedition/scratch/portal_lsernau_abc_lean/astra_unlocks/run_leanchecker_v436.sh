#!/bin/bash
set -eu

HERE="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks"
REPO="$HERE/../repo"
OUT="$HERE/.verify"
V="4.36.0"
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v$V"
LEANCHECKER="$LEAN_SYSROOT/bin/leanchecker"
P="$REPO/.lake"

export LEAN_PATH="$OUT/$V:$P/build/lib/lean"
for d in "$P"/packages/*/; do
  export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
MATH0_SP="[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/studies/strassen-positivstellensatz-converse"
if [ -d "$MATH0_SP/.lake/build/lib/lean" ]; then
  export LEAN_PATH="$LEAN_PATH:$MATH0_SP/.lake/build/lib/lean"
fi
export LEAN_PATH="$LEAN_PATH:$LEAN_SYSROOT/lib/lean"

RECEIPT="$HERE/LEANCHECKER_V436_RECEIPT.md"
{
  echo "# Independent LeanChecker Verification Receipt (Lean v$V)"
  echo
  echo "- Timestamp UTC: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "- Binary: \`$LEANCHECKER\`"
  echo "- Sysroot: \`$LEAN_SYSROOT\`"
  echo
  echo "| Module | Mode | Result | Elapsed |"
  echo "|---|---|---|---|"
} > "$RECEIPT"

FAILED=0

run_check() {
  local mod="$1"
  local mode="$2"
  local t0 t1 dt
  t0=$(date +%s)
  if [ "$mode" = "fresh" ]; then
    if "$LEANCHECKER" --fresh "$mod" >/tmp/lc_out.txt 2>&1; then
      t1=$(date +%s); dt=$((t1 - t0))
      echo "PASS (--fresh) $mod (${dt}s)"
      echo "| \`$mod\` | \`--fresh\` | PASS (RC=0) | ${dt}s |" >> "$RECEIPT"
    else
      t1=$(date +%s); dt=$((t1 - t0))
      echo "FAIL (--fresh) $mod (${dt}s): $(head -n 5 /tmp/lc_out.txt)"
      echo "| \`$mod\` | \`--fresh\` | FAIL | ${dt}s |" >> "$RECEIPT"
      FAILED=1
    fi
  else
    if "$LEANCHECKER" "$mod" >/tmp/lc_out.txt 2>&1; then
      t1=$(date +%s); dt=$((t1 - t0))
      echo "PASS $mod (${dt}s)"
      echo "| \`$mod\` | replay | PASS (RC=0) | ${dt}s |" >> "$RECEIPT"
    else
      t1=$(date +%s); dt=$((t1 - t0))
      echo "FAIL $mod (${dt}s): $(head -n 5 /tmp/lc_out.txt)"
      echo "| \`$mod\` | replay | FAIL | ${dt}s |" >> "$RECEIPT"
      FAILED=1
    fi
  fi
}

# 1. Standalone constructive Strassen refinement (--fresh replays all deps)
run_check "PQ07TightMoves" "fresh"

# 2. All 14 remaining Astra unlock modules (against v4.36.0 + abc-lean/Mathlib)
for mod in \
  Erdos936FromAbc \
  Erdos977FromAbc \
  Erdos936Unconditional \
  FCBridge \
  SeedCatalytic \
  Astra.Range \
  Astra.Defs \
  Astra.GluedSystem \
  Astra.Pullback \
  Astra.Vanishing \
  Astra.OnLine \
  Astra.Count \
  Astra.Slope \
  Astra.Rational
do
  run_check "$mod" "replay"
done

# 3. Upstream flagship modules in lsernau/abc-lean
for mod in Theorems.Abc Theorems.Riemann Theorems.SumProduct; do
  run_check "$mod" "replay"
done

echo >> "$RECEIPT"
if [ "$FAILED" -eq 0 ]; then
  echo "**VERDICT: 18/18 MODULES PASSED leanchecker (RC=0)**" >> "$RECEIPT"
  echo "ALL 18/18 PASSED"
else
  echo "**VERDICT: SOME MODULES FAILED**" >> "$RECEIPT"
  echo "SOME FAILED"
fi
exit "$FAILED"
