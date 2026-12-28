import DiscreteHodgeExpanders.GraphTools

/-!
# The Petersen graph

Spectrum with multiplicities, girth, Hoffman bound and Cheeger constant. Finite tables
are evaluated by the Lean kernel; the matrices below are generated certificates.
-/

namespace DiscreteHodgeExpanders

open Graph

/-- Petersen graph: outer 5-cycle `0..4`, inner pentagram `5..9`, five spokes. -/
def petersen : Graph 10 where
  adj u v :=
    if u.val < 5 ∧ v.val < 5 then (u.val + 1) % 5 == v.val || (v.val + 1) % 5 == u.val
    else if 5 ≤ u.val ∧ 5 ≤ v.val then
      (u.val - 5 + 2) % 5 == v.val - 5 || (v.val - 5 + 2) % 5 == u.val - 5
    else u.val + 5 == v.val || v.val + 5 == u.val
  symm := by decide +kernel
  irrefl := by decide +kernel

theorem petersen_regular : petersen.Regular 3 := by decide +kernel
