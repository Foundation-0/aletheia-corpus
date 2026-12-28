import FiniteFieldsCyclotomy.Parity.Part0
import FiniteFieldsCyclotomy.Parity.Part1
import FiniteFieldsCyclotomy.Parity.Part2
import FiniteFieldsCyclotomy.Parity.Part3
import FiniteFieldsCyclotomy.Parity.Part4
import FiniteFieldsCyclotomy.Parity.Part5
import FiniteFieldsCyclotomy.Parity.Part6
import FiniteFieldsCyclotomy.Parity.Part7

/-!
# Parity of the Lean checker and the Python checker

The rows are in `Parity/`, written by `src/verify.py --write`.
-/

namespace FiniteFieldsCyclotomy

/-- All rows. -/
def allRows : List Row :=
  rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7

/-- **Parity.** On every row the verdict of the Lean checker, computed by the kernel, equals the
verdict of the Python program, fault code included. -/
theorem parity : allRows.all rowOk = true := by
  simp only [allRows, List.all_append, parity0, parity1, parity2, parity3, parity4, parity5, parity6, parity7,
    Bool.and_self]

theorem allRows_length : allRows.length = 1386 := by decide +kernel

/-- Every accepted row states a true theorem. -/
theorem accepted_rows_valid (r : Row) (hr : r ∈ allRows)
    (h0 : r.2.2.2 = 0) : Valid ⟨r.1, r.2.1, r.2.2.1⟩ := by
  have h := List.all_eq_true.1 parity r hr
  rw [rowOk, beq_iff_eq, h0, code_eq_zero] at h
  exact check_sound _ h

end FiniteFieldsCyclotomy
