/- Reading edition
Combines degree and height computability with vanishing hypotheses to obtain effective
uniform abc, then uses rational height and radical hypotheses to recover effective abc.
-/

import P.Arithmetic.D.DegreeAndThresholdComputabilityStatements
import P.Arithmetic.R.RationalHeightAndRadicalStatements
import P.Arithmetic.V.VanishingThresholdsAndAbcReductions

namespace ArithmeticCore.E.AdmissibleBounds
open ArithmeticCore.HeightElimination

theorem vanishing_reduction_of_computability (hP : NatPowPrimrec) (hC : ComputableNatArithmetic) (hK :
    requiredDegreeComputability) (hA : heightThresholdComputability) :
    ArithmeticCore.E.vanishingToEffectiveUniformAbc := by
  intro fieldSizeBound cF hCFSpec2 hcF hO hF hFAux hG hExistsHom hCApplied
  obtain ⟨s, degreeFn, kf, hmf, hkf, hc⟩ := hExistsHom
  obtain ⟨F, hFc, hF'⟩ := hCApplied
  have hk : Computable₂ fun d t => requiredDegree d (exponentR d t) s (certificateScaleIndex s d t)
      (degreeFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t)) :=
    hK hP hC s degreeFn kf hmf hkf
  have hS : Computable₂ fun d t => fieldSizeBound (requiredDegree d (exponentR d t) s (certificateScaleIndex s d t)
      (degreeFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t))) :=
    hCFSpec2.comp₂ hk
  have hCompositeComputable : Computable₂ fun d t => F (fieldSizeBound (requiredDegree d (exponentR d t) s
      (certificateScaleIndex s d t) (degreeFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ hCompositeComputable (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (fieldSizeBound (requiredDegree d (exponentR d t) s (certificateScaleIndex s d t)
      (degreeFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t)))) + 1) *
      fieldSizeBound (requiredDegree d (exponentR d t) s (certificateScaleIndex s d t)
          (degreeFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF hCompositeComputable hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact bound_of_zero _ _
  obtain ⟨h1, h2, h3, h4⟩ := encode_lower_bounds2 s (certificateScaleIndex s d t) (degreeFn (certificateScaleIndex s d t))
      (kf (certificateScaleIndex s d t)) hd (two_le_deg_param d t)
  obtain ⟨k, hk⟩ : ∃ k, k = requiredDegree d (exponentR d t) s (certificateScaleIndex s d t)
      (degreeFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have hKLeBlockSize : k ≤ fieldSizeBound k := le_trans (by nlinarith) hs
  have hFSpec := hF' (AuxVar2 (exponentR d t) × Fin d) (Fin 7 × Fin d) Unit (degreeFn (certificateScaleIndex s d t) +
      1) (d + 1) (fieldSizeBound k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hKLeBlockSize) (h3.trans hKLeBlockSize)
  have hOApplied := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 hFSpec
  rw [hk] at hOApplied
  exact hG cF hF hFAux s (degreeFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t)) d t _ _ hd (hc _) hOApplied

theorem uniform_reduction_of_rational_bounds (hP : NatPowPrimrec) (hH : RationalHeightFormula) (hV :
    PrimeNormValuationCriterion) (hI : PrimeNormInjective) (hN : RadicalBoundOfPrimeNormLaws) (hQ :
    NaturalInequalityOfHeightAndRadical) :
    ArithmeticCore.E.uniformToEffectiveAbc := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end ArithmeticCore.E.AdmissibleBounds
