import AbcConjecture.NumberFields.Effective.Bounds.StatementComputable
import AbcConjecture.NumberFields.Effective.Bounds.StatementRational
import AbcConjecture.NumberFields.Plan.Part01

namespace AbcNumberFields.E.Bounds
open AbcNumberFields.UniformInequality

theorem uniformEffOf (hP : CompPow) (hC : CompClosure) (hK : ComputableCertificateBound) (hA : ComputableAbcBound) : AbcNumberFields.E.UniformEffOf := by
  intro integralCoordDegreeBound cF hszO hcF hO hF hAl hG hCert hCalc
  obtain ⟨s, mf, kf, hmf, hkf, hc⟩ := hCert
  obtain ⟨F, hFc, hF'⟩ := hCalc
  have hk : Computable₂ fun d t => kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t)) :=
    hK hP hC s mf kf hmf hkf
  have hS : Computable₂ fun d t => integralCoordDegreeBound (kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t))) :=
    hszO.comp₂ hk
  have hJ : Computable₂ fun d t => F (integralCoordDegreeBound (kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ hJ (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (integralCoordDegreeBound (kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t)))) + 1) *
      integralCoordDegreeBound (kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF hJ hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact at_zero _ _
  obtain ⟨h1, h2, h3, h4⟩ := reduction_constant_lower_bounds s (lN s d t) (mf (lN s d t)) (kf (lN s d t)) hd (two_le_rN d t)
  obtain ⟨k, hk⟩ : ∃ k, k = kA d (rN d t) s (lN s d t) (mf (lN s d t)) (kf (lN s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have hkk : k ≤ integralCoordDegreeBound k := le_trans (by nlinarith) hs
  have hcalc := hF' (FieldLetter (rN d t) × Fin d) (Fin 7 × Fin d) Unit (mf (lN s d t) + 1) (d + 1) (integralCoordDegreeBound k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hkk) (h3.trans hkk)
  have hcO := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 hcalc
  rw [hk] at hcO
  exact hG cF hF hAl s (mf (lN s d t)) (kf (lN s d t)) d t _ _ hd (hc _) hcO

theorem abcQEffOf (hP : CompPow) (hH : HtRat) (hV : ValRat) (hI : NormInjRat) (hN : RationalRadicalBoundOf) (hQ : NatAtOfAt) :
    AbcNumberFields.E.AbcQEffOf := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end AbcNumberFields.E.Bounds
