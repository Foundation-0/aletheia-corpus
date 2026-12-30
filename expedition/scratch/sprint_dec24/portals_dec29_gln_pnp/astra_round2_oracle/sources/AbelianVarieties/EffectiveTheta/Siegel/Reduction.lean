import AbelianVarieties.EffectiveTheta.Siegel.HermiteReduction
import AbelianVarieties.EffectiveTheta.Siegel.UpperBound
import AbelianVarieties.EffectiveTheta.ModularAction.Generators
import AbelianVarieties.ThetaFunctions.ThetaSeries.Sections

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem one_le_of_norm_Th_le (h : InSiegelHalfSpace₂ Ω) {t : ℝ} (k : ∀ a, ‖ThetaSeriesValue Ω a‖ ≤ t) : 1 ≤ t := by
  have e := ThetaSections.co_Th h 0
  have z : ThetaSections.ci (0 : Fin g → ℤ) = 0 := funext fun i => by simp [ThetaSections.ci]
  simp only [ThetaSections.co, ThetaSections.complexify_zero, z, zero_dotProduct, mul_zero, add_zero, neg_zero, ThetaSections.ex_zero, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := ThetaSections.cube 0) (f := fun x => ThetaSeriesValue Ω (0, x))
    (by simp [ThetaSections.vol]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, ThetaSections.vol] using this

theorem exists_norm_Th_le (h : InSiegelHalfSpace₂ Ω) : ∃ t : ℝ, ∀ a, ‖ThetaSeriesValue Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := exists_above h.2
  simp only [← jet_none h.1, jet_eq_moment]
  exact ⟨_, fun a => k.norm_moment_le (isWeight_elim none) a (m := 0) fun l => by
    simpa [imForm] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem exists_normal (h : InSiegelHalfSpace₂ Ω) : ∃ W, ReflTransGen Step Ω W ∧ InSiegelHalfSpace₂ W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    HermiteReduced (W.map im) ∧ ∀ c, ∃ a, ‖ThetaSeriesValue W c‖ = ‖ThetaSeriesValue Ω a‖ := by
  obtain ⟨U, hU⟩ := exists_hermiteReduced h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := Step.rotate Ω _ u
  have n₁ := exists_norm_Th_rotate h _ u
  have e : inBasis U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [inBasis, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.siegel h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := Step.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.siegel h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := exists_norm_Th_translate h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem exists_reduced (h : InSiegelHalfSpace₂ Ω) : ∃ W, Reduced W ∧ ReflTransGen Step Ω W := by
  obtain ⟨t, ht⟩ := exists_norm_Th_le h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖ThetaSeriesValue Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := one_le_of_norm_Th_le h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, her, n⟩ := exists_normal h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, her⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((Step.invert W i).siegel hW) fun c => by
      obtain ⟨a, ha⟩ := exists_norm_Th_invert hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), im_diag_pos hW i]
      have := hk b
      rw [show ‖ThetaSeriesValue (partialInversion i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖ThetaSeriesValue Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (ThetaSeriesValue Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (Step.invert W i)).trans s'⟩

end ThetaBound
