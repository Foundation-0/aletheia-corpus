import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.Assembly.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F

open IsogenyEstimate Polynomial

theorem FrameEx_holds : IsogenyEstimate.F.FrameEx := by
  intro K _ _ W _
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hsp : (W.twoTorsionPolynomial.toPoly.map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).1 hsp
  have hd : W.twoTorsionPolynomial.discr ≠ 0 :=
    W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.2 two_ne_zero)
  obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).1 hd
  have hroot : ∀ t ∈ ({x, y, z} : Multiset (AlgebraicClosure K)),
      aeval t W.twoTorsionPolynomial.toPoly = 0 := by
    intro t ht
    rw [← h3, Cubic.map_roots, mem_roots'] at ht
    have := ht.2
    rwa [IsRoot.def, eval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y - x) two_pos
  refine ⟨{ e := ![x, y, z], s := s, root := ?_, inj := ?_, sq := by simpa using hs }⟩
  · intro i
    fin_cases i
    · exact hroot x (by simp)
    · exact hroot y (by simp)
    · exact hroot z (by simp)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all


end IsogenyEstimate.F
