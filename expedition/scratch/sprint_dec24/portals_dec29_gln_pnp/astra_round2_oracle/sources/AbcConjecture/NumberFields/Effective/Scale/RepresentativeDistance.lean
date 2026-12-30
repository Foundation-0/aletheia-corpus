import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

theorem rpDistOf : StdRepGramDistOf := by
  intro kits hMild A d n K hK σ _ _ Z a b y y' e e' i i' c c' hF hy hy' hi hi' hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTM, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRD, hNM, -, -, hIC, -, -⟩ :=
    kits.rep
  have hL := hMild K hK
  have hπ := hK.prob.1
  have hμ := hK.mu_nonneg
  have hlost := hK.lost.2.1
  have hlost₀ := hK.lost.1
  have hcμ : 0 ≤ (c : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c) hμ
  have hcμ' : 0 ≤ (c' : ℝ) * K.μ := mul_nonneg (Nat.cast_nonneg c') hμ
  have htr0 : 0 ≤ K.S.tr := Real.sqrt_nonneg _
  have htr1 := hK.tr_le_one
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.mul_pow_le (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.one_le_pow 59
    push_cast at h₁
    linarith
  have hroom : (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.lost < K.S.W.card := by
    refine hK.lt_card ?_
    calc (c : ℝ) * K.μ + c' * K.μ + 0 + K.S.lost ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hroom₁ : (c : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hroom
    linarith
  have hroom₂ : (c' : ℝ) * K.μ + 0 < K.S.W.card := by
    refine lt_of_le_of_lt ?_ hroom
    linarith
  have hQ1 : 1 ≤ K.Q := le_trans (by norm_num) hK.Q_ge
  have hc60 : c ≤ K.Q ^ 60 := le_trans (Nat.le_add_right c c') (hc.trans (pow_le_pow_right₀ hQ1 (by norm_num)))
  have hc60' : c' ≤ K.Q ^ 60 := le_trans (Nat.le_add_left c' c) (hc.trans (pow_le_pow_right₀ hQ1 (by norm_num)))
  have hlow := hL.low c y hy.1 hc60
  have hlow' := hL.low c' y' hy'.1 hc60'
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ (j : ℝ) * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have r : IsRep K.S Z a y e (10 * K.π) (c * K.μ) :=
    hTM K.S Z (fun P E => K.S.ζ P E a) y e _ _ e _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : IsRep K.S Z b y' e' (10 * K.π) (c' * K.μ) :=
    hTM K.S Z (fun P E => K.S.ζ P E b) y' e' _ _ e' _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := hRD K.S Z a b y y' e e' _ _ _ _ r r' hlow hlow' hF hroom
  have hN := hNM K.S Z a y e _ _ _ r hF hroom₁
  have hN' := hNM K.S Z b y' e' _ _ _ r' hF hroom₂
  have hI := hIC K.S Z a b y y' e e' _ _ _ _ r r' hlow hlow' hF hroom
  have he' : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : nrm y ≤ gd K.S a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans (by linarith), ?_, hN.2.1, hN.2.2, ?_⟩
  · refine hI.trans ?_
    have h₁ : e' * nrm y ≤ e' * (gd K.S a 0 + e) := mul_le_mul_of_nonneg_left hny he'
    have h₂ : K.S.tr ^ 2 / 2 ≤ 1 := by nlinarith
    nlinarith
  · simp [gd, Gam]

end AbcNumberFields.E.Scale
