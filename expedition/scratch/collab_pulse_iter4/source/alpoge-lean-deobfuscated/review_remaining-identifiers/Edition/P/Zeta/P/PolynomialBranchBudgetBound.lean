/- Reading edition
For sufficiently large x, bounds the branch expression including its additional scaling
cost by h²x^(100c0) under the stated weight and size constraints.
-/

module

public import P.Zeta.D.DyadicDepthPowerBounds
public import P.Zeta.H.HeightBudgetArithmeticEstimates

@[expose] public section

open scoped NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

open ZetaTheory ZetaTheory.GridApproximation ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_polynomial_branch_threshold (w₀ : Setup2 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (hFrickeTransform : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W : ℝ, ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ logBound6 : ℝ, x ^ 2 ≤ logBound6 →
    logBound6 ≤ 2 * x ^ 2 + logHeightBound w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      0 ≤ h * W * logBound6 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ∧
      h * W * logBound6 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ≤ h ^ 2 * x ^ (100 * c₀) ∧
      heightBudget5 (Fintype.card (L ≃ₐ[ℚ] L)) n (invSqrtGridCard N n M)
          (h * W * logBound6 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
            (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
          (x ^ c₀) h ν (assemblyConstant w₀ ϖ) eL + binaryPrecision A x * (x ^ c₀) ^ 46 ≤ h ^ 2 * x ^ (100 * c₀) ∧
      (2 : ℝ) ^ binaryPrecision A x / (64 * n) *
          (heightBudget5 (Fintype.card (L ≃ₐ[ℚ] L)) n (invSqrtGridCard N n M)
            (h * W * logBound6 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (assemblyConstant w₀ ϖ) eL + binaryPrecision A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀) := by
  classical
  set d : ℕ := Fintype.card (L ≃ₐ[ℚ] L) with hdDef
  have hOneLeD : (1 : ℝ) ≤ d := by
    have : 0 < d := Fintype.card_pos
    exact_mod_cast this
  set baseTerm := assemblyConstant w₀ ϖ with hWeightLower
  set valuation_comap_is_equiv := logHeightBound w₀ ϖ with hEvalDef
  have hLogTermNonneg : 0 ≤ valuation_comap_is_equiv := by
    have : 0 ≤ Real.log (max (baseAssemblyConstant w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    simp only [hEvalDef, logHeightBound]
    linarith
  set envConst : ℝ := 3 + valuation_comap_is_equiv + |C| + δ with hWithinBoundsFirst
  set E2 : ℝ := 3000 * d * envConst + |baseTerm| * (4000 * d + 50) + 2 * |baseTerm| + 3 + (4 * A + 25) with hWithinBoundsSecond
  set B : ℝ := |C| / (25 * c₁ ^ 2) with hB
  have hEnvNonneg : 0 ≤ envConst := by positivity
  have hEnvLeE : envConst ≤ E2 := by
    have : envConst ≤ 3000 * d * envConst := le_mul_of_one_le_left hEnvNonneg (by linarith)
    have := abs_nonneg baseTerm
    have : 0 ≤ |baseTerm| * (4000 * d + 50) := by positivity
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (max 32 E2) ((B + 1) ^ 5), ?_⟩
  intro x hx n hn1 hnx N M hN hM hK W hAux hMulLe h hLower hSAuxiliary logBound6 hXSqLog hLogQBound ν hSignBound hν eL hAuxNonneg hAuxLeOne
  have hx32 : 32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hE2LeX : E2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB : (B + 1) ^ 5 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hK1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have hOneLeN : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hNLeXPow : (n : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have e : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [← e]
    exact hnx
  have hNLeX : (n : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have hKP : ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| :=
    le_trans hK (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self aQ))
  have hP1 : 1 ≤ x ^ |aQ| := Real.one_le_rpow hx1 (abs_nonneg _)
  have hXPowLe2 : x ^ |aQ| * x ^ 7 ≤ x ^ c₀ :=
    rpow_mul_pow_seven_le hx1 (by linarith [abs_nonneg aQ])
  have hxS : x ≤ x ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ] : (1 : ℝ) ≤ c₀)
    rwa [Real.rpow_one] at this
  have hS1 : 1 ≤ x ^ c₀ := by linarith
  have hHNonneg : 0 ≤ h := by linarith
  rw [rpow_hundred_mul_eq_pow hx0.le]
  set S : ℝ := x ^ c₀ with hSEq3
  set P : ℝ := x ^ |aQ| with hPEq
  set K : ℝ := ((N * n * M : ℕ) : ℝ) with hKEq
  have hSPowLeH : S ^ 50 ≤ h := hSAuxiliary
  set δ' : ℝ := δ / (1000 * d) with hOneLePairDegree
  have hDeltaNonneg : 0 ≤ δ' := by positivity
  have hDeltaLe : δ' ≤ δ := div_le_self hδ.le (by linarith)
  have key : |C| * (n : ℝ) ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have h1 := mul_sq_le_sq_of_small hx1 hB0 (by linarith) hNLeXPow hxB
    have hc : 0 < 25 * c₁ ^ 2 := by positivity
    have e : |C| = 25 * c₁ ^ 2 * B := by
      simp only [hB]
      field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have hWNonneg : 0 ≤ W := by
    have : 0 ≤ K * (c₁ ^ 2 * n / (4 * β₀)) := by positivity
    linarith
  have hLogQNonneg : 0 ≤ logBound6 := le_trans (by positivity) hXSqLog
  have hEstimate := weighted_energy_nonneg (by linarith) hHNonneg hOneLeN hx1 hβ₀ hFrickeTransform hAux hXSqLog hDeltaNonneg key
  have hMainBound6 := weighted_energy_le_quartic (C := C) (by linarith) hKP hHNonneg hOneLeN hNLeX hWNonneg hMulLe hLogQNonneg hLogQBound hLogTermNonneg hDeltaNonneg hDeltaLe
  obtain ⟨ha0, haBound, haSpec⟩ := widthDenominator_bounds hK1
  have hY := heightBudget_add_le (baseTerm := baseTerm) (A := A) (eL := eL) hOneLeD hOneLeN hNLeX hx1 hxS hXPowLe2 hP1 ha0 haBound
    (le_trans haSpec hKP) hEstimate hMainBound6 hEnvNonneg hLower hSignBound hν hAuxNonneg hAuxLeOne hA hE2LeX
  have hfin : h * S ^ 50 ≤ h ^ 2 * S ^ 100 := by
    have l1 : h * S ^ 50 ≤ h * S ^ 150 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) hHNonneg
    have e : h * S ^ 150 = (h * S ^ 100) * S ^ 50 := by ring
    have hLogRatioLe6 : (h * S ^ 100) * S ^ 50 ≤ (h * S ^ 100) * h := mul_le_mul_of_nonneg_left hSPowLeH (by positivity)
    have e2 : (h * S ^ 100) * h = h ^ 2 * S ^ 100 := by ring
    linarith
  have hHSPowMono : h * S ^ 48 ≤ h * S ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) hHNonneg
  refine ⟨hEstimate, ?_, by linarith, ?_⟩
  · have l1 : h * (P * x ^ 4) * envConst ≤ h * S * S := by
      have hPXLeS : P * x ^ 4 ≤ S :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by linarith)) hXPowLe2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPXLeS hHNonneg) (le_trans hEnvLeE (le_trans hE2LeX hxS)) hEnvNonneg
        (by positivity)
    have hLogRatioLe6 : h * S * S ≤ h * S ^ 50 := by
      have e : h * S * S = h * S ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) hHNonneg
    linarith
  · set Y := heightBudget5 d n (invSqrtGridCard N n M) (h * W * logBound6 + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x))
      S h ν baseTerm eL + binaryPrecision A x * S ^ 46 with hYDef
    have hCoeffNonneg : 0 ≤ (2 : ℝ) ^ binaryPrecision A x / (64 * n) := by positivity
    have f1 : (2 : ℝ) ^ binaryPrecision A x / (64 * n) ≤ S ^ 2 :=
      two_pow_depth_div_le_sq hA hx1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ]))
        (by linarith) hOneLeN
    rcases le_total Y 0 with hYSign | hYSign
    · have l1 : (2 : ℝ) ^ binaryPrecision A x / (64 * n) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCoeffNonneg hYSign
      have hLogRatioLe6 : 0 ≤ h ^ 2 * S ^ 100 := by positivity
      linarith
    · have l1 : (2 : ℝ) ^ binaryPrecision A x / (64 * n) * Y ≤ S ^ 2 * (h * S ^ 48) :=
        mul_le_mul f1 hY hYSign (by positivity)
      have e : S ^ 2 * (h * S ^ 48) = h * S ^ 50 := by ring
      linarith

end ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le
