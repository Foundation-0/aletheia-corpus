/-
Track S256 / EXP-Q123 Arm A — kernel dependency audit.

Prints `#print axioms` for EVERY exported theorem of `S256Resistance.lean`.
Each must depend only on the standard `Init` axioms (`propext`, `Quot.sound`,
`Classical.choice`) or on none. No proof-hole, reduce-bool, or compiler-trust
axioms are permitted.

Build & run (pure toolchain, zero external packages):
  lean -o <dir>/S256Resistance.olean S256Resistance.lean
  LEAN_PATH=<dir> lean VerifyAxioms.lean
-/

import S256Resistance

-- Section 1: PosRat exact order (6)
#print axioms S256Resistance.PosRat.le_refl
#print axioms S256Resistance.PosRat.lt_imp_le
#print axioms S256Resistance.PosRat.eq_imp_le
#print axioms S256Resistance.PosRat.eq_symm
#print axioms S256Resistance.PosRat.le_trans
#print axioms S256Resistance.PosRat.eq_of_num_den_eq

-- Section 2: series & parallel commutativity / associativity (4)
#print axioms S256Resistance.series_comm
#print axioms S256Resistance.parallel_comm
#print axioms S256Resistance.series_assoc
#print axioms S256Resistance.parallel_assoc

-- Section 3: strict parallel gain / dominance, strict series gain (6)
#print axioms S256Resistance.parallel_lt_left
#print axioms S256Resistance.parallel_lt_right
#print axioms S256Resistance.parallel_le_left
#print axioms S256Resistance.parallel_le_right
#print axioms S256Resistance.series_gt_left
#print axioms S256Resistance.series_gt_right

-- Section 4: Thomson-Rayleigh monotonicity, non-strict + strict (6)
#print axioms S256Resistance.series_mono
#print axioms S256Resistance.parallel_mono
#print axioms S256Resistance.series_strict_mono_left
#print axioms S256Resistance.series_strict_mono_right
#print axioms S256Resistance.parallel_strict_mono_left
#print axioms S256Resistance.parallel_strict_mono_right

-- Section 5: tree monotonicity (1)
#print axioms S256Resistance.effRes_mono

-- Section 6: strict back-pressure / Lyapunov propagation (5)
#print axioms S256Resistance.effRes_strict_raise
#print axioms S256Resistance.backpressure_strict_and
#print axioms S256Resistance.backpressure_strict_and_right
#print axioms S256Resistance.backpressure_lyapunov_or
#print axioms S256Resistance.backpressure_lyapunov_or_right

-- Section 7: channel addition + Physarum erosion descent (3)
#print axioms S256Resistance.add_or_branch_strict_drop
#print axioms S256Resistance.physarum_erosion_strict_drop
#print axioms S256Resistance.leaf_erosion_drop
