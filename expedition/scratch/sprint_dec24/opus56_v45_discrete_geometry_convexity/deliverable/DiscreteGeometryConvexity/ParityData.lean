import DiscreteGeometryConvexity.Parity.Part0
import DiscreteGeometryConvexity.Parity.Part1
import DiscreteGeometryConvexity.Parity.Part2
import DiscreteGeometryConvexity.Parity.Part3
import DiscreteGeometryConvexity.Parity.Part4
import DiscreteGeometryConvexity.Parity.Part5
import DiscreteGeometryConvexity.Parity.Part6
import DiscreteGeometryConvexity.Parity.Part7

/-!
# Parity of the Lean checker and the Python checker

This file is written by `src/verify_package.py --write`.
-/

namespace DiscreteGeometryConvexity

/-- All rows. -/
def allRows : List (Nat × List (List Int) × Nat) :=
  rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7

/-- **Parity.** On every row the verdict of the Lean checker, computed by the kernel, equals the
verdict of the Python program, fault code included. -/
theorem parity : allRows.all rowOk = true := by
  simp only [allRows, List.all_append, parity0, parity1, parity2, parity3, parity4, parity5, parity6, parity7,
    Bool.and_self]

theorem allRows_length : allRows.length = 1638 := by decide +kernel

/-- Every accepted row states a true theorem. -/
theorem accepted_rows_valid (r : Nat × List (List Int) × Nat) (hr : r ∈ allRows)
    (h0 : r.2.2 = 0) : Valid ⟨r.1, r.2.1⟩ := by
  have h := List.all_eq_true.1 parity r hr
  rw [rowOk, beq_iff_eq, h0, code_eq_zero] at h
  exact check_sound _ h

end DiscreteGeometryConvexity
