import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F

lemma norm_complexPsi_mul_norm_le (X : ℂ) (hX : 2 ≤ ‖X‖) : ‖complexPsi X‖ * ‖X‖ ≤ 16 := by
  have h1 : ‖X‖ ≤ ‖1 + X‖ + 1 := by
    have := norm_sub_le (1 + X) 1
    simpa using this
  have hpos : 0 < ‖1 + X‖ := by linarith
  have hsq : ‖X‖ ^ 2 ≤ 4 * ‖1 + X‖ ^ 2 := by nlinarith
  have hn : ‖complexPsi X‖ = 4 * ‖X‖ / ‖1 + X‖ ^ 2 := by
    unfold complexPsi
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma norm_complexPsi_le_of_norm_le_half (Y : ℂ) (hY : ‖Y‖ ≤ 1 / 2) : ‖complexPsi Y‖ ≤ 16 * ‖Y‖ := by
  have h1 : 1 ≤ ‖1 + Y‖ + ‖Y‖ := by
    have := norm_sub_le (1 + Y) Y
    simpa using this
  have hpos : 0 < ‖1 + Y‖ := by linarith
  have hsq : 1 ≤ 4 * ‖1 + Y‖ ^ 2 := by nlinarith
  have hn : ‖complexPsi Y‖ = 4 * ‖Y‖ / ‖1 + Y‖ ^ 2 := by
    unfold complexPsi
    rw [norm_div, norm_mul, norm_pow]
    norm_num
  rw [hn, div_le_iff₀ (by positivity)]
  have hY0 : 0 ≤ ‖Y‖ := norm_nonneg Y
  nlinarith

lemma norm_iterate_complexPsi_mul_norm_le (d : ℕ) (X : ℂ) (hX : (2 : ℝ) * 16 ^ d < ‖X‖) :
    ∀ m : ℕ, m + 1 ≤ d → ‖complexPsi^[m + 1] X‖ * ‖X‖ ≤ 16 ^ (m + 1) := by
  have h16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  intro m
  induction m with
  | zero =>
    intro _
    simpa using norm_complexPsi_mul_norm_le X (by linarith)
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    set Y := complexPsi^[m + 1] X with hYdef
    have hpow : (16 : ℝ) ^ (m + 1) * 16 ≤ 16 ^ d := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hXpos : 0 < ‖X‖ := by linarith
    have hY0 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have hYs : ‖Y‖ ≤ 1 / 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hstep : complexPsi^[m + 1 + 1] X = complexPsi Y := by
      rw [Function.iterate_succ_apply']
    rw [hstep]
    have := norm_complexPsi_le_of_norm_le_half Y hYs
    calc ‖complexPsi Y‖ * ‖X‖ ≤ 16 * ‖Y‖ * ‖X‖ := by gcongr
      _ = 16 * (‖Y‖ * ‖X‖) := by ring
      _ ≤ 16 * 16 ^ (m + 1) := by gcongr
      _ = 16 ^ (m + 1 + 1) := by ring

theorem psiComplex : PsiComplex := by
  intro d z i j hij hjd norms_le_uniformBound
  obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
  have hm : m + 1 ≤ d := by omega
  rw [add_comm i (m + 1), Function.iterate_add_apply]
  set X := complexPsi^[i] z with hXdef
  have hb := norm_iterate_complexPsi_mul_norm_le d X norms_le_uniformBound m hm
  have h16 : (1 : ℝ) ≤ 16 ^ d := one_le_pow₀ (by norm_num)
  have hpow : (16 : ℝ) ^ (m + 1) ≤ 16 ^ d := pow_le_pow_right₀ (by norm_num) hm
  have hXpos : 0 < ‖X‖ := by linarith
  have hY0 : 0 ≤ ‖complexPsi^[m + 1] X‖ := norm_nonneg _
  by_contra hc
  rw [not_le] at hc
  nlinarith

end AbcNumberFields.F
