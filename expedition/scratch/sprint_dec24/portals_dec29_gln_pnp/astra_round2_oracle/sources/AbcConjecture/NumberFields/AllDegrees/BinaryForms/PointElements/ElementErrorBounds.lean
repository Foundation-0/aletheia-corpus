import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

private lemma poly_le_pow {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hq2 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hr4 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma losses_le_error {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (poly_le_pow (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem formDataOfRaw (hC : CoverFacts) (hL : LogNormLaws) : FormDataOfPointElements := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hoh R
  obtain ⟨hD, hμ, hℓΛ, hΛ, hLq⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ coverLog F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hLL : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLΛ : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ errorUnit F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hd1 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hdΛ : 1 + Real.log (finrank ℚ F) ≤ errorUnit F := by
      unfold errorUnit
      linarith
    exact (hLq q).trans (mul_le_mul_of_nonneg_right hdΛ (by linarith))
  have hE := losses_le_error hr hH hΛ hℓΛ hLΛ
  have ho : formError q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + errorUnit F) := rfl
  rw [← ho] at hE
  have hqℓ : 0 ≤ (q : ℝ) * coverLog F := mul_nonneg hq hℓ
  have hrℓ : 0 ≤ (r : ℝ) * coverLog F := mul_nonneg (by linarith) hℓ
  have hr4ℓ : 0 ≤ (r : ℝ) ^ 4 * coverLog F := mul_nonneg (by positivity) hℓ
  have hqL : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hL0
  have ho0 : 0 ≤ formError q r F H := by linarith
  have hh0 : 0 ≤ h := ho0.trans hoh
  have hqh : 0 ≤ (q : ℝ) * h := mul_nonneg hq hh0
  have hqo : 0 ≤ (q : ℝ) * formError q r F H := mul_nonneg hq ho0
  have hKh : 0 ≤ (K : ℝ) * h := mul_nonneg hK hh0
  have hKo : 0 ≤ (K : ℝ) * formError q r F H := mul_nonneg hK ho0
  obtain ⟨hA0, hAY, -⟩ := hL F (pointValue j G z) (pointValue j G z) R.value_ne R.value_ne
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6, h8, h9, hu⟩ := R.sizes
  have hφ := R.lead_size
  have hβr : lh (z (.inl 2)) ≤ r * lh (z (.inl 2)) :=
    le_mul_of_one_le_left (logHouse_nonneg₆ _) (by linarith)
  have hha : lh (z (.inl 0)) ≤ h + formError q r F H := by linarith
  have hKa : (K : ℝ) * lh (z (.inl 0)) ≤ K * (h + formError q r F H) := mul_le_mul_of_nonneg_left hha hK
  have hna' : h - formError q r F H ≤ logNorm (z (.inl 0)) := by linarith
  have hKn : (K : ℝ) * (h - formError q r F H) ≤ K * logNorm (z (.inl 0)) := mul_le_mul_of_nonneg_left hna' hK
  have hrs₀ : (r : ℝ) * lh s₀ ≤ r * (2 * coverLog F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have b0 : lh (z (.inl 0)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b1 : lh (z (.inl 1)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b2 : lh (z (.inl 2)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b3 : lh (z (.inl 3)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b7 : lh (z (.inl 7)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b4 : lh (z (.inl 4)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b5 : lh (z (.inl 5)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b6 : lh (z (.inl 6)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b8 : lh (z (.inl 8)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  have b9 : lh (z (.inl 9)) ≤ (K + q + 1) * (h + formError q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨hA0, by linarith⟩, ⟨hha, by linarith, hna'⟩, ⟨by linarith, by linarith⟩, by linarith [R.gain], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
  · linarith [hu i]

end AbcNumberFields.DegreeFree.Form.Data
