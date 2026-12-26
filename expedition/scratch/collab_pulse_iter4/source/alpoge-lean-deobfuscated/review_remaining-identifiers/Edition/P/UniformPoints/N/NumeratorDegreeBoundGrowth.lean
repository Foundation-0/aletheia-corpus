/- Reading edition
Controls the recursive quantities numBound and degBound at level 6 and index 4 · i. The resulting degree bound
gives low-degree relations for dependent tuples in the span of rational functions with a common denominator.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.E.EffectiveNullstellensatzDegreeBounds
set_option autoImplicit false

namespace UniformPoints2.Relations3.W
open UniformPoints2.W ChevalleyThm.MvPolynomialC

theorem control_numBound_and_degBound (K d : ℕ) (h : d + 1 ≤ K) (i : ℕ) : Control 6 (4 * i) K (numBound K (fun _ => d + 1) i) ∧ Control 6 (4 * i) K (degBound K (fun _ => d + 1) i) := by
  induction i with
  | zero =>
    rw [numBound_zero, degBound_zero]
    exact ⟨.pairSub, .pairSub⟩
  | succ i ih =>
    have a : Control 6 (4 * i + 1 + 1) K (numBound K (fun _ => d + 1) (i + 1)) := by
      rw [numBound_succ]
      exact (ih.1.mul ih.2).mul (.pairSub h)
    refine ⟨a.mono (by omega), ?_⟩
    rw [degBound_succ]
    exact ((a.pow a).mul (ih.2.mono (by omega))).mono (by omega)

theorem rel : UniformPoints2.W.UniformRelationDegreeForRatios := by
  refine ⟨fun σ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1), fun σ => ?_,
    fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => UniformPoints2.AlgebraicRelationBounds.reduction_main hN X L ξ a b c h ha hb⟩
  have a : Control (6 + 1) 4 σ ((σ + 1) ^ σ + 1 + (σ + 1)) := Control.add (j := 3) (.succ_of_scale_by_q (j := 2) (.pow (j := 1) (.succ_of_scale_by_q (j := 0) .pairSub) .pairSub)) (.succ_of_scale_by_q (j := 2) .pairSub)
  have b : Control (6 + 1) 4 σ (4 * (σ + 1)) := Control.mul (j := 3) (.discriminant_estimates_le_bound (j := 2)) (.succ_of_scale_by_q (j := 2) .pairSub)
  have c := Control.ultrafilterProd (control_numBound_and_degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 1) (Nat.add_comm 1 (σ + 1) ▸ Nat.add_le_add_right (Nat.le_add_left 1 _) (σ + 1)) (σ + 1)).2 a b
  exact (Control.mul (j := 6) (.succ_of_scale_by_q (j := 5) .pairSub) c).mono
end UniformPoints2.Relations3.W
