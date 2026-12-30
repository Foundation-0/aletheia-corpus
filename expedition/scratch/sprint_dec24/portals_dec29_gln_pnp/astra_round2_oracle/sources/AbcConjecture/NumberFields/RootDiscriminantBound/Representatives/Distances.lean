import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

theorem rpDistOf : StdRepGramDistOf := by
  intro hMostTorsionFarFromZeros hGram hMove hMetric hMild A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.mu_nonneg
  have hlost := hK.lost_le_mu
  have htr0 : 0 ≤ K.S.tr := Real.sqrt_nonneg _
  have htr1 := hK.tr_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.mul_pow_le (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_pow 59
    push_cast at h₁
    linarith
  have hroom : (c : ℝ) * K.μ + c' * K.μ + K.S.lost < K.S.card := by
    refine hK.lt_card ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.lost ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hsumLeQpow : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.Q_ge]) (by norm_num))
  have hlow := (hMild K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hsumLeQpow)
  have hlow' := (hMild K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hsumLeQpow)
  have hπ := hK.prob.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.IsStandardRep Z w d x f j m →
      K.S.IsRep Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (hMostTorsionFarFromZeros K.S).mono hx.2 le_rfl fun P hP hR => (hMove K.S P Z w d x f _ hP hR).near x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hMetric K.S Z w a b y y' e e' _ _ _ hF hlow hlow' (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hroom
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (hGram K.S a b).2.2⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
