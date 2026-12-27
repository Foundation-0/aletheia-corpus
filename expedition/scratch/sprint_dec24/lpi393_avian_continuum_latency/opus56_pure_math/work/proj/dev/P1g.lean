theorem omegaC_mono {K' : ℝ} (hχ : 0 < χ) (hK : 0 < K) (hKK : K ≤ K') :
    omegaC χ η K ≤ omegaC χ η K' := by
  unfold omegaC
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub_right
  apply Real.sqrt_le_sqrt
  have : K ^ 2 ≤ K' ^ 2 := pow_le_pow_left₀ hK.le hKK 2
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * χ ^ 2 by positivity)
  linarith

/-- The critical delay decreases with the eigenvalue, so the largest one decides. -/
theorem tauCrit_antitone {K' : ℝ} (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hKK : K ≤ K') :
    tauCrit χ η K' ≤ tauCrit χ η K := by
  have h1 := (omegaC_spec (η := η) hχ hK).1
  have h2 := omegaC_mono (η := η) hχ hK hKK
  unfold tauCrit
  refine div_le_div₀ (Real.arctan_nonneg.2 (by positivity)) ?_ h1 h2
  apply Real.arctan_mono
  exact div_le_div_of_nonneg_left hη (by positivity) (mul_le_mul_of_nonneg_left h2 hχ.le)

/-- Simple sufficient rule: `K tau <= eta` is always inside the stable region. -/
theorem tauCrit_lower_bound (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) :
    η / K ≤ tauCrit χ η K := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  set w := omegaC χ η K with hwdef
  have hφ0 : 0 ≤ Real.arctan (η / (χ * w)) := Real.arctan_nonneg.2 (by positivity)
  have hroot : √(1 + (η / (χ * w)) ^ 2) = K / (χ * w ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; nlinarith
  have hs : Real.sin (Real.arctan (η / (χ * w))) = η * w / K := by
    rw [Real.sin_arctan, hroot]; field_simp
  have h := Real.sin_le hφ0
  rw [hs] at h
  rw [tauCrit, ← hwdef, le_div_iff₀ hw]
  calc η / K * w = η * w / K := by ring
    _ ≤ _ := h

/-- Whole-network version: all modes `0 < K <= Kmax` are stable below the threshold of
the largest one. -/
theorem network_delay_stable {Kmax : ℝ} (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K)
    (hKK : K ≤ Kmax) (hτ0 : 0 ≤ τ) (hτ : τ < tauCrit χ η Kmax) {z : ℂ}
    (hz : delayChar χ η K τ z = 0) : z.re < 0 :=
  delay_stable_below hχ hη hK hτ0 (hτ.trans_le (tauCrit_antitone hχ hη hK hKK)) hz
