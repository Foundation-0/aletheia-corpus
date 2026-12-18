#!/bin/bash
# verify_all_astra_unlocks.sh
# Wave 3D — Serialized verification of ALL Astra unlock deliverables.
# Run AFTER task-62807 (repo --pool lean build) completes.
# Does NOT modify repo/ — only reads from it and writes to astra_unlocks/.verify/
#
# Usage: bash verify_all_astra_unlocks.sh
# Env:   LEAN_THREADS (default: 2), V (default: 4.36.0)

set -eu

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$HERE/../repo"
OUT="$HERE/.verify"
V="${V:-4.36.0}"
THREADS="${LEAN_THREADS:-2}"
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v$V"
LEAN_BIN="$LEAN_SYSROOT/bin/lean"

mkdir -p "$OUT"
cd "$HERE"

echo "=== Wave 3D Astra Unlocks Verification ==="
echo "Lean: $V ($LEAN_BIN)"
echo "Repo: $REPO"
echo "Output: $OUT"
echo "Threads: $THREADS"
echo

# Build LEAN_PATH from repo's already-built oleans (read-only) + exact toolchain sysroot
P="$REPO/.lake"
export LEAN_PATH="$OUT/$V:$P/build/lib/lean:$LEAN_SYSROOT/lib/lean"
for d in "$P"/packages/*/; do
  export LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
# Also include math0 StrassenPositivstellensatz if present
MATH0_SP="[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/studies/strassen-positivstellensatz-converse"
if [ -d "$MATH0_SP/.lake/build/lib/lean" ]; then
  export LEAN_PATH="$LEAN_PATH:$MATH0_SP/.lake/build/lib/lean"
fi
mkdir -p "$OUT/$V/Astra"

run_lean() {
  local src="$1"; local name="$2"
  echo "--- [$name] $src"
  if "$LEAN_BIN" -j"$THREADS" -o "$OUT/$V/$name.olean" "$src" 2>&1; then
    echo "    PASS: $name"
    return 0
  else
    echo "    FAIL: $name"
    return 1
  fi
}

FAILED=0

# ============================================================
# Phase 1: FC-conditional theorems (no repo dependency beyond mathlib)
# ============================================================
echo
echo "=== Phase 1: FC-conditional (mathlib only) ==="

# 1a. Erdos936FromAbc.lean — conditional on AbcConjecture
run_lean "Erdos936FromAbc.lean" "Erdos936FromAbc" || FAILED=1

# 1b. Erdos977FromAbc.lean — conditional on AbcConjecture (imports Erdos936FromAbc)
run_lean "Erdos977FromAbc.lean" "Erdos977FromAbc" || FAILED=1

# ============================================================
# Phase 2: Unconditional theorems (need repo's Theorems.Abc)
# ============================================================
echo
echo "=== Phase 2: Unconditional (need repo Theorems.Abc) ==="

if [ -f "$P/build/lib/lean/Theorems/Abc.olean" ]; then
  # 2a. Erdos936Unconditional.lean
  run_lean "Erdos936Unconditional.lean" "Erdos936Unconditional" || FAILED=1

  # 2b. FCBridge.lean — WARNING: has known type error at line 8 (fc_abc)
  # The second theorem (erdos_977.variants.factorial) compiles fine.
  echo "--- [FCBridge] FCBridge.lean (WARNING: fc_abc has known type error)"
  if "$LEAN_BIN" -j"$THREADS" -o "$OUT/$V/FCBridge.olean" "FCBridge.lean" 2>&1; then
    echo "    PASS: FCBridge"
  else
    echo "    FAIL: FCBridge (expected: fc_abc type error at line 8)"
    echo "    The erdos_977.variants.factorial theorem may still have compiled — check output above."
    FAILED=1
  fi
else
  echo "SKIP: Theorems/Abc.olean not found in repo build. Run task-62807 first."
  FAILED=1
fi

# ============================================================
# Phase 3: Seed catalytic theorems (need repo's New.Seed)
# ============================================================
echo
echo "=== Phase 3: Seed Catalytic (need repo New.Seed.Main) ==="

if [ -f "$P/build/lib/lean/New/Seed/Main.olean" ]; then
  run_lean "SeedCatalytic.lean" "SeedCatalytic" || FAILED=1
else
  echo "SKIP: New/Seed/Main.olean not found in repo build."
  FAILED=1
fi

# ============================================================
# Phase 4: PQ-07 tight moves (need math0 StrassenPositivstellensatz)
# ============================================================
echo
echo "=== Phase 4: PQ-07 Tight Moves (need math0) ==="

if [ -d "$MATH0_SP" ]; then
  # First ensure math0's StrassenPositivstellensatz oleans are available
  # (they may need to be built separately — check-pq script in .check/ does this)
  if [ ! -f "$OUT/$V/StrassenPositivstellensatz/StrassenConverse.olean" ]; then
    mkdir -p "$OUT/$V/StrassenPositivstellensatz"
    for f in RatQ FarkasStrong StrassenConverse; do
      echo "  Building math0 dependency: StrassenPositivstellensatz/$f"
      "$LEAN_BIN" -j"$THREADS" -R "$MATH0_SP" \
        -o "$OUT/$V/StrassenPositivstellensatz/$f.olean" \
        "$MATH0_SP/StrassenPositivstellensatz/$f.lean" 2>&1 || {
          echo "    FAIL: math0 dependency $f"; FAILED=1;
        }
    done
  fi
  run_lean "PQ07TightMoves.lean" "PQ07TightMoves" || FAILED=1
else
  echo "SKIP: math0 strassen-positivstellensatz-converse not found at $MATH0_SP"
  FAILED=1
fi

# ============================================================
# Phase 5: Sharpened ABC chain (Astra/* isolated modules)
# ============================================================
echo
echo "=== Phase 5: Sharpened ABC chain (Astra/*) ==="

# These import from repo's New.* modules but with Astra.* replacements.
# They must be compiled in dependency order.
ASTRA_ORDER="Range Defs GluedSystem Pullback Vanishing OnLine Count Slope Rational"

for mod in $ASTRA_ORDER; do
  src="Astra/$mod.lean"
  if [ -f "$src" ]; then
    run_lean "$src" "Astra/$mod" || FAILED=1
  else
    echo "SKIP: $src not found"
  fi
done

# ============================================================
# Phase 6: #print axioms audit on all compiled theorems
# ============================================================
echo
echo "=== Phase 6: Axiom Audit ==="

AXIOM_CHECK="$OUT/$V/axiom_check.lean"
cat > "$AXIOM_CHECK" <<'EOF'
import Erdos936FromAbc
import Erdos977FromAbc
#print axioms Erdos936.erdos_936.variants.two_pow_add_one_of_abc
#print axioms Erdos936.erdos_936.variants.two_pow_sub_one_of_abc
#print axioms Erdos936.erdos_936.variants.factorial_add_one_of_abc
#print axioms Erdos936.erdos_936.variants.factorial_sub_one_of_abc
#print axioms erdos_936_two_pow_add_one_of_abc
#print axioms erdos_936_two_pow_sub_one_of_abc
#print axioms erdos_936_factorial_add_one_of_abc
#print axioms erdos_936_factorial_sub_one_of_abc
#print axioms Erdos977.factorial_of_abc
#print axioms Erdos977.radical_le_exp_of_smooth
EOF

if [ -f "$OUT/$V/Erdos936FromAbc.olean" ] && [ -f "$OUT/$V/Erdos977FromAbc.olean" ]; then
  echo "--- Axion check: conditional theorems"
  "$LEAN_BIN" -j"$THREADS" "$AXIOM_CHECK" 2>&1 || true
fi

# Unconditional axiom check (only if Phase 2 passed)
if [ -f "$OUT/$V/Erdos936Unconditional.olean" ]; then
  AXIOM_CHECK2="$OUT/$V/axiom_check2.lean"
  cat > "$AXIOM_CHECK2" <<'EOF'
import Erdos936Unconditional
#print axioms Theorems.abc
#print axioms Erdos936.erdos_936.variants.two_pow_add_one
#print axioms Erdos936.erdos_936.variants.two_pow_sub_one
#print axioms Erdos936.erdos_936.variants.factorial_add_one
#print axioms Erdos936.erdos_936.variants.factorial_sub_one
#print axioms erdos_936_two_pow_add_one
#print axioms erdos_936_two_pow_sub_one
#print axioms erdos_936_factorial_add_one
#print axioms erdos_936_factorial_sub_one
EOF
  echo "--- Axiom check: unconditional theorems"
  "$LEAN_BIN" -j"$THREADS" "$AXIOM_CHECK2" 2>&1 || true
fi

# Sharpened abc axiom check
if [ -f "$OUT/$V/Astra/Rational.olean" ]; then
  AXIOM_CHECK3="$OUT/$V/axiom_check3.lean"
  cat > "$AXIOM_CHECK3" <<'EOF'
import Astra.Rational
#print axioms Abc.abc_explicit_sharp
#print axioms Abc.log_le_of_add_eq
#print axioms Abc.sharp_rat
EOF
  echo "--- Axiom check: sharpened abc"
  # Need Astra modules on LEAN_PATH
  export LEAN_PATH="$OUT/$V:$LEAN_PATH"
  "$LEAN_BIN" -j"$THREADS" "$AXIOM_CHECK3" 2>&1 || true
fi

# Seed catalytic axiom check
if [ -f "$OUT/$V/SeedCatalytic.olean" ]; then
  AXIOM_CHECK4="$OUT/$V/axiom_check4.lean"
  cat > "$AXIOM_CHECK4" <<'EOF'
import SeedCatalytic
#print axioms Tensor.tight_catalytic_iff
#print axioms Tensor.catalytic_square_obstruction
EOF
  echo "--- Axiom check: Seed catalytic"
  "$LEAN_BIN" -j"$THREADS" "$AXIOM_CHECK4" 2>&1 || true
fi

# PQ-07 axiom check
if [ -f "$OUT/$V/PQ07TightMoves.olean" ]; then
  AXIOM_CHECK5="$OUT/$V/axiom_check5.lean"
  cat > "$AXIOM_CHECK5" <<'EOF'
import PQ07TightMoves
#print axioms StrassenPositivstellensatz.TensorProfile.finite_power_tight_moves
EOF
  echo "--- Axiom check: PQ-07 tight moves"
  "$LEAN_BIN" -j"$THREADS" "$AXIOM_CHECK5" 2>&1 || true
fi

# ============================================================
# Phase 7: leanchecker --fresh (if available)
# ============================================================
echo
echo "=== Phase 7: leanchecker --fresh ==="

LEANCHECKER="$HOME/.elan/toolchains/leanprover--lean4---v$V/bin/leanchecker"
if [ -f "$LEANCHECKER" ]; then
  echo "--- leanchecker --fresh: PQ07TightMoves (standalone)"
  "$LEANCHECKER" --fresh PQ07TightMoves 2>&1 && echo "    OK (--fresh): PQ07TightMoves" || { echo "    LEANCHECKER FAIL: PQ07TightMoves"; FAILED=1; }
  for mod in Erdos936FromAbc Erdos977FromAbc Erdos936Unconditional FCBridge SeedCatalytic Astra.Rational; do
    echo "--- leanchecker: $mod"
    "$LEANCHECKER" "$mod" 2>&1 && echo "    OK: $mod" || { echo "    LEANCHECKER FAIL: $mod"; FAILED=1; }
  done
else
  echo "SKIP: leanchecker not found at $LEANCHECKER"
fi

# ============================================================
# Summary
# ============================================================
echo
echo "=== Verification Summary ==="
if [ "$FAILED" -eq 0 ]; then
  echo "ALL CHECKS PASSED"
else
  echo "SOME CHECKS FAILED (see above)"
  echo "Known issue: FCBridge.lean fc_abc type error at line 8 (fix: .prod fun p => (p : ℝ))"
fi
echo "Output directory: $OUT"
exit "$FAILED"
