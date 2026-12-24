/- Reading edition
Combines power scaling identities, height bounds in dyadic linear regions and auxiliary
counting estimates to derive a conditional affine line estimate.
-/

module
public import P.Arithmetic.D.DerivativeBoundsUnderLinearChange
public import P.Arithmetic.Q.QuadraticIrrationalStripCount

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace QuadraticIrrationalStrip
open MvPolynomial

theorem root_scale_power_identities (M : ℝ) (n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    1 ≤ M ^ (1 / (48 * n : ℝ)) ∧ M ^ (1 / (48 * n : ℝ)) ≤ (M ^ (1 / (48 * n : ℝ))) ^ n ∧
      M = ((M ^ (1 / (48 * n : ℝ))) ^ n) ^ 48 ∧
      ∀ j : ℕ, (M ^ j) ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ j := by
  have hMNonneg : 0 ≤ M := by linarith
  have hNPos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 1 ≤ M ^ (1 / (48 * n : ℝ)) := Real.one_le_rpow hM (by positivity)
  refine ⟨hr, ?_, ?_, fun j => ?_⟩
  · calc M ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr hn
  · rw [← pow_mul, ← Real.rpow_natCast (M ^ _) (n * 48), ← Real.rpow_mul hMNonneg]
    have h : (1 / (48 * n : ℝ)) * ((n * 48 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [h, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hMNonneg, ← Real.rpow_mul hMNonneg,
      mul_comm]

theorem budget_le_dyadic_linear_bound (a κ B : ℝ) (z : ℤ × ℤ) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1 / 4) (hB : 1 ≤ B)
    (h1 : B ≤ (z.2 : ℝ)) (h2 : (z.2 : ℝ) ≤ 2 * B) (h3 : |(z.1 : ℝ) - a * z.2| ≤ κ * z.2) :
    budget z ≤ (2 * |a| + 4) * B := by
  have hWitness : 0 ≤ (z.2 : ℝ) := by linarith
  have hu : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by
    calc |(z.1 : ℝ)| = |((z.1 : ℝ) - a * z.2) + a * z.2| := by ring_nf
      _ ≤ |(z.1 : ℝ) - a * z.2| + |a * z.2| := abs_add_le _ _
      _ = |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by rw [abs_mul, abs_of_nonneg hWitness]
  have ha : 0 ≤ |a| := abs_nonneg a
  unfold budget
  rw [abs_of_nonneg hWitness]
  nlinarith

theorem val_mul3 (g h : BinaryPolynomial2) (z : ℤ × ℤ) : val (g * h) z = val g z * val h z := by
  simp [val, ev]

theorem mem_power_region_one_iff (a κ c : ℝ) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood 1 a κ c ↔
      |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < (z.2 : ℝ) := by
  simp [curveNeighborhood]

end QuadraticIrrationalStrip

open QuadraticIrrationalStrip in
theorem assemble_scaled_affine_line_estimate : EvenCaseAssembly := by
  intro hChain hDyadic hIrrApprox hSize hMainApp f k a b ha hHomogMonic hk hEstimateStep
  obtain ⟨F, a', b', haPrimeNeA, hF, hsupp, htop, -⟩ := id hEstimateStep
  set n : ℕ := (4 * k + 2) * k with hn
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  set ε : ℝ := 1 / (48 * n : ℝ) with hsEq2
  have hε : 0 < ε := by positivity
  obtain ⟨H₁, C₁, hH₁, hC₁, hchain⟩ := hChain f ε hε
  obtain ⟨H₂, sizeConst, hH₂, kappa, c₀, hKappa, hc₀, hsize⟩ := hSize f k a b ε hk hε hEstimateStep
  have hd : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr haPrimeNeA)
  set κ : ℝ := min kappa (min (1 / 4) (|a' - a| / 4)) with hKappaDef
  have hκ : 0 < κ := lt_min hKappa (lt_min (by norm_num) (by positivity))
  have hKappaLe13 : κ ≤ kappa := min_le_left _ _
  have hκ₁ : κ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hKappaLe : κ ≤ |a' - a| / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℝ := max c₀ 1 with hcDef
  set sizeConstMax : ℝ := max sizeConst 1 with hCsDef
  have hCsOne : 1 ≤ sizeConstMax := le_max_right _ _
  set A₀ : ℝ := (|a'| + 1) / |a' - a| * C₁ with hA₀
  have hA0Nonneg : 0 ≤ A₀ := by positivity
  set c₂ : ℝ := 2 * |a| + 4 with hc₂
  have hC2Pos : 0 < c₂ := by positivity
  set D₀ : ℝ := (c₂ * sizeConstMax) ^ ε with hDAux
  have hD0Nonneg : 0 ≤ D₀ := by positivity
  set Γ : ℝ := (A₀ * c₂ * D₀) ^ (k - 2) with hΓ
  obtain ⟨countConst, hCount⟩ := card_quadratic_irrational_strip_le F k a b a' b' κ sizeConstMax Γ hk ha hHomogMonic haPrimeNeA hκ hκ₁ hKappaLe hsupp htop hMainApp hIrrApprox
  have hsub : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood 1 a κ c →
      ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood 1 a kappa c₀ := by
    intro z hz
    rw [mem_power_region_one_iff] at hz ⊢
    have hWitness : 0 ≤ (z.2 : ℝ) := by linarith [le_max_right c₀ 1, hz.2]
    exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right hKappaLe13 hWitness),
      lt_of_le_of_lt (le_max_left _ _) hz.2⟩
  refine ⟨κ, c, hκ, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  refine hDyadic f (H₁ * H₂) (curveNeighborhood 1 a κ c) (1 / 8) (max sizeConstMax (2 * max countConst 0)) ((4 * k + 2 : ℕ) : ℝ)
    (mul_ne_zero hH₁ hH₂) (by norm_num) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hz
    have h : c < (q : ℝ) := hz.2
    have h1 : (1 : ℝ) ≤ q := by linarith [le_max_right c₀ 1]
    exact_mod_cast h1
  · intro z hz hH
    rw [val_mul3] at hH
    have h := (hsize z (hsub z hz) (right_ne_zero_of_mul hH)).1
    rw [Real.rpow_natCast]
    have h0 : 0 ≤ (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := by positivity
    calc (z.2 : ℝ) ≤ sizeConst * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := h
      _ ≤ max sizeConstMax (2 * max countConst 0) * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) h0
  · intro N B hN hB T hT
    have hM : 1 ≤ 2 * N := by linarith
    obtain ⟨hr, hrLeY, hTwoNEqYPow48, hRootPow⟩ := root_scale_power_identities (2 * N) n hM hn1
    set r : ℝ := (2 * N) ^ (1 / (48 * n : ℝ)) with hrDef
    set y : ℝ := r ^ n with hyDef
    have hy : 1 ≤ y := le_trans hr hrLeY
    have hy0 : 0 ≤ y := by linarith
    have hNNonneg : 0 ≤ N := by linarith
    have hCountApp := hCount y B T hy hB ?_
    · have hYPowLe : y ^ 42 ≤ 2 * N ^ (7 / 8 : ℝ) := by
        have e1 : y ^ 42 = (2 * N) ^ (7 / 8 : ℝ) := by
          rw [hTwoNEqYPow48, ← Real.rpow_natCast y 48, ← Real.rpow_mul hy0, ← Real.rpow_natCast y 42]
          norm_num
        have e2 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [e1, Real.mul_rpow (by norm_num) hNNonneg]
        exact mul_le_mul_of_nonneg_right e2 (by positivity)
      have hConstLeMax : countConst * y ^ 42 ≤ max countConst 0 * y ^ 42 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hNSevenEighthsNonneg : 0 ≤ N ^ (7 / 8 : ℝ) := by positivity
      rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
      have hm : 0 ≤ max countConst 0 := le_max_right _ _
      nlinarith [le_max_right sizeConstMax (2 * max countConst 0), mul_le_mul_of_nonneg_left hYPowLe hm]
    · intro z hz
      obtain ⟨hzT, hH, hfN, h1, h2⟩ := hT z hz
      rw [val_mul3] at hH
      have hLeftNe := left_ne_zero_of_mul hH
      have hRightNe := right_ne_zero_of_mul hH
      have ht := (mem_power_region_one_iff a κ c z).1 hzT
      obtain ⟨hzSize, hss⟩ := hsize z (hsub z hzT) hRightNe
      have hAbsNonneg : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
      have hf1 : 1 + |(val f z : ℝ)| ≤ 2 * N := by linarith
      refine ⟨h1, h2, ht.1, ?_, ?_⟩
      · calc |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ sizeConst * (1 + |(val f z : ℝ)|) ^ (1 + ε) := hss
          _ ≤ sizeConstMax * (2 * N) ^ (1 + ε) :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hf1 (by positivity))
              (by positivity) (by positivity)
          _ = sizeConstMax * (2 * N * r) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ sizeConstMax * y ^ 49 := by
            rw [pow_succ, ← hTwoNEqYPow48]
            gcongr
      · have hStepEst := iterate_pderiv_linear_forms_bound f F a b a' b' haPrimeNeA hF C₁ ε (by linarith) z (hchain z hLeftNe) (k - 2)
        have hBudgetApp := budget_le_dyadic_linear_bound a κ B z hκ.le hκ₁ hB h1 h2 ht.1
        have hBudgetPos : 0 < budget z := by unfold budget; positivity
        have hBC : B ≤ sizeConstMax * (2 * N) ^ (4 * k + 2) :=
          calc B ≤ (z.2 : ℝ) := h1
            _ ≤ sizeConst * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := hzSize
            _ ≤ sizeConstMax * (2 * N) ^ (4 * k + 2) :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hf1 _)
                (by positivity) (by positivity)
        have hC2BLe : c₂ * B ≤ c₂ * sizeConstMax * (2 * N) ^ (4 * k + 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBC hC2Pos.le
        have hBudgetPowLe : budget z ^ ε ≤ D₀ * r ^ (4 * k + 2) := by
          calc budget z ^ ε ≤ (c₂ * sizeConstMax * (2 * N) ^ (4 * k + 2)) ^ ε :=
                Real.rpow_le_rpow hBudgetPos.le (hBudgetApp.trans hC2BLe) hε.le
            _ = D₀ * r ^ (4 * k + 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), hRootPow]
        have hBudgetPowLe2 : budget z ^ (1 + ε) ≤ c₂ * B * (D₀ * r ^ (4 * k + 2)) := by
          rw [Real.rpow_add hBudgetPos, Real.rpow_one]
          exact mul_le_mul hBudgetApp hBudgetPowLe (by positivity) (by positivity)
        have hDegLeN : (4 * k + 2) * (k - 2) ≤ n := by
          rw [hn]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hrk : r ^ ((4 * k + 2) * (k - 2)) ≤ y := pow_le_pow_right₀ hr hDegLeN
        have hBudgetPowNonneg : 0 ≤ budget z ^ (1 + ε) := by positivity
        calc |MvPolynomial.eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b']
              ((MvPolynomial.pderiv 0)^[k - 2] F)|
            ≤ (A₀ * budget z ^ (1 + ε)) ^ (k - 2) * |(val f z : ℝ)| := hStepEst
          _ ≤ (A₀ * (c₂ * B * (D₀ * r ^ (4 * k + 2)))) ^ (k - 2) * (2 * N) := by
            gcongr
            linarith
          _ = (A₀ * c₂ * D₀ * B * r ^ (4 * k + 2)) ^ (k - 2) * (2 * N) := by ring
          _ = Γ * B ^ (k - 2) * r ^ ((4 * k + 2) * (k - 2)) * (2 * N) := by
            rw [hΓ, pow_mul, mul_pow, mul_pow]
          _ ≤ Γ * B ^ (k - 2) * y * y ^ 48 := by
            rw [← hTwoNEqYPow48]
            gcongr
          _ = Γ * B ^ (k - 2) * y ^ 49 := by ring

end ArithmeticCore.Deduction2.BinaryValues2
