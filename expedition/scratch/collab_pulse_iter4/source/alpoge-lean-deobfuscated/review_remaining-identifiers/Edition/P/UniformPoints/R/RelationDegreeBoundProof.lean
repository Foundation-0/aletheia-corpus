/- Reading edition
Derives a uniform bound for the degrees of algebraic relations from section growth.
The proof verifies the Control estimate for (s + 1) · ((s · (s + 1)) ^ s + 1).
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.D.DependentElementsRelationDegree
import P.UniformPoints.H.HeightCharacterizationAndAssembly
set_option autoImplicit false
namespace UniformPoints2.TranscendenceHeights.W
open UniformPoints2.W UniformBounds2

theorem relation_degree_of_section_growth (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.W.RelationDegreeFromSectionGrowth := by
  refine ⟨fun s => (s + 1) * ((s * (s + 1)) ^ s + 1), fun s => Control.mono (j := 5) (.mul (.succ_of_scale_by_q .pairSub) (.succ_of_scale_by_q (.pow (.mul .pairSub (.succ_of_scale_by_q .pairSub)) .pairSub))), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D coordForm ι _ x top hs l u ⟨_, u0, hWeightedBound, hVolume⟩ t _ w hw dep
  obtain ⟨A, hASpec, d, e⟩ := exists_relation_totalDegree_le_of_not_algebraicIndependent (n := Fintype.card σ) (s := s) x top (by rw [← coordForm.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]) (fun b hbMem =>
    ⟨inWidth D (l * b), u ^ b, pow_ne_zero _ u0, (derivation_space_properties_proof k K fg σ z D coordForm _).1, hVolume b hbMem, fun τ _ y a hy ha => mem_weightedDerivationSpace_iff.2 fun O hO => by
      have hLe := (UniformPoints2.TranscendenceHeights.ht_le_of_forall_valuation_le (b := x) (O := O)).1 le_rfl
      rw [mul_comm l, mul_comm (u ^ b)]
      refine ((hWeightedBound O hO).pow b).smul ?_
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le hLe.1) _), one_mul, map_prod]
      refine (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left₀ zero_le (UniformPoints2.TranscendenceHeights.valuation_le_of_mem_span O hO.2 hLe.2 (hy i)) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hLe.1 ha⟩) w hw dep
  refine ⟨A, hASpec, d.trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ ?_)), e⟩
  rcases Nat.eq_zero_or_pos s with rfl | p
  · rw [Nat.le_zero.1 hs]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans (Nat.pow_le_pow_right (Nat.mul_pos p s.succ_pos) hs)

end UniformPoints2.TranscendenceHeights.W
