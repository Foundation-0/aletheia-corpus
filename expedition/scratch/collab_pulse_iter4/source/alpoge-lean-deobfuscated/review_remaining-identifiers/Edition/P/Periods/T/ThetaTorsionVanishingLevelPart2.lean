/- Reading edition
Computes how theta functions transform under lattice shifts and uses this to show that the
product level function satisfies the torsion vanishing property for homogeneous
polynomials.
-/

import P.Periods.E.ElementaryBoundFunctionsPart2
import P.Periods.T.ThetaSeriesDirectionalDerivatives
import P.Periods.T.ThetaRelationsAnnihilateJets
import P.Periods.T.ThetaSectionGridNonvanishing

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.FaltingsHeightBounds MvPolynomial

private theorem theta_translate_shift {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (a : V (Fin g)) :
    thetaVector N Ω (remaining_condition Ω a) = ex (-(hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) • fun b => thetaCharacteristicPhase b * trivialAbelianVariety N Ω a b := by
  funext b
  have e := congrFun (right_jet_eq_weighted_theta_sum (P := (Ω, remaining_condition Ω a)) h b) (.inl (.inl true))
  simp only [thetaJetEntry, combinedThetaValue, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, weightedThetaSeries4,
    thetaJetWeight, one_mul] at e
  rw [thetaVector, e, Pi.smul_apply, smul_eq_mul, theta_const_eq_translate h, translate_theta_char_eq_tsum h.1, ← mul_assoc, mul_mul_mul_comm,
    ← ex_add2, neg_add_cancel, ex_zero2, one_mul]

theorem torsion_vanishing_level_product : TorsionVanishingLevel productLevel := by
  intro g N k hN h₂ hk
  refine ⟨Nat.mul_pos hN hk, fun τ G h hG hz z => ?_⟩
  have even := even_iff_two_dvd.2 h₂
  obtain ⟨P, hP⟩ := CellAssignment.exists_differential_equiv_rat h
  obtain ⟨a, rfl⟩ := P.surjective z
  have link (a) : eval (thetaVector N τ (remaining_condition τ a)) G = 0 ↔
      eval (fun b => thetaCharacteristicPhase b * trivialAbelianVariety N τ a b) G = 0 := by
    rw [theta_translate_shift h, eval_smul_of_isHomogeneous hG, mul_eq_zero_iff_left (pow_ne_zero _ (ex_ne_zero2 _))]
  rw [hP, link]
  by_contra ne
  obtain ⟨l, hl⟩ := (IsWeightedAutomorphic.eval (x := fun a b => thetaCharacteristicPhase b * trivialAbelianVariety N τ a b) (w := 1)
    (fun b => (IsWeightedAutomorphic.const _).mul (isSection_theta_const h even b)) hG).exists_torsion_representation h even (Nat.mul_pos hN hk).ne'
    dvd_rfl (Function.ne_iff.2 ⟨a, ne⟩)
  refine hl ((link _).1 ?_)
  rw [scaledShiftPoint, periodMap_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hz l.1 l.2

end PeriodLatticeRealization
