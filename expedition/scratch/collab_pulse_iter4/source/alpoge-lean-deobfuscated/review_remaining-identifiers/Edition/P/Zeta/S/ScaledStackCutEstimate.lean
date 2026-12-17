/- Reading edition
Proves the error C0r²o + t^(−9/10) is at most Θ^(−A)√M/200 for large exponents, then
combines this with weighted stack bounds into a cut estimate for scaled descending stacks.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.W.WeightedStackComparisonBounds


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BranchSpaceBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.ProjectiveLineShells

open Classical

theorem error_le_theta_pow_sqrt_div {C₀ A Θ t x o : ℝ} {r M c N : ℕ} (hC₀ : 1 ≤ C₀) (hΘ : 100 ≤ Θ) (hThetaPowLeT9 : Θ ^ c ≤ t)
    (hxc : x ^ c ≤ t) (hr : (r : ℝ) ≤ x + 1) (hONonneg : 0 ≤ o) (ho : o ≤ t ^ (-(6 / 10 : ℝ)))
    (hM : 1 ≤ (M : ℝ)) (hFortyLeC : 40 ≤ c) (hTwentyALeC : 20 * A ≤ c) (hN : 200 * (4 * C₀ + 1) ≤ N) (hFortyNLeC : 40 * N ≤ c) :
    C₀ * r ^ 2 * o + t ^ (-(9 / 10 : ℝ)) ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
  have hc0 : 0 < c := by omega
  have hThetaOne : 1 ≤ Θ := by linarith
  have hTGeOne : 1 ≤ t := le_trans (one_le_pow₀ hThetaOne) hThetaPowLeT9
  have hTNonneg2 : 0 ≤ t := by linarith
  set b : ℝ := t ^ ((1 : ℝ) / 40) with hb
  have hBPow : ∀ k : ℕ, b ^ k = t ^ ((k : ℝ) / 40) := by
    intro k
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hTNonneg2]
    congr 1
    ring
  have hb1 : 1 ≤ b := Real.one_le_rpow hTGeOne (by norm_num)
  have hBPos : 0 < b := by linarith
  have hTEq : t = b ^ 40 := by rw [hBPow]; norm_num
  have hbAux : 200 * (4 * C₀ + 1) ≤ b := by
    have h1 : ((100 : ℝ) ^ N) ^ 40 ≤ b ^ 40 := by
      rw [← hTEq, ← pow_mul]
      calc (100 : ℝ) ^ (N * 40) ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
        _ ≤ t := hThetaPowLeT9
    have h2 : (100 : ℝ) ^ N ≤ b := le_of_pow_le_pow_left₀ (by norm_num) hBPos.le h1
    have h3 : (1 : ℝ) + N * 99 ≤ (1 + 99) ^ N := one_add_mul_le_pow (by norm_num) N
    norm_num at h3
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hxb : x ≤ b := by
    by_contra hlt
    push_neg at hlt
    have h1 : b ^ c < x ^ c := pow_lt_pow_left₀ hlt hBPos.le (by omega)
    have h2 : b ^ 40 ≤ b ^ c := pow_le_pow_right₀ hb1 hFortyLeC
    linarith
  have hRSqLe : (r : ℝ) ^ 2 ≤ 4 * b ^ 2 := by
    have h1 : (r : ℝ) ≤ 2 * b := by linarith
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have ho' : o ≤ (b ^ 24)⁻¹ := by
    rw [hBPow, ← Real.rpow_neg hTNonneg2]
    convert ho using 2
    norm_num
  have hTPowEq : t ^ (-(9 / 10 : ℝ)) = (b ^ 36)⁻¹ := by
    rw [hBPow, ← Real.rpow_neg hTNonneg2]
    norm_num
  have hBInvLe : (b ^ 2)⁻¹ ≤ Θ ^ (-A) := by
    rcases le_or_gt A 0 with hA | hA
    · have h1 : 1 ≤ Θ ^ (-A) := Real.one_le_rpow hThetaOne (by linarith)
      have h2 : (b ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
      linarith
    · rw [Real.rpow_neg (by linarith)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      calc Θ ^ A = (Θ ^ c) ^ (A / c) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            field_simp
        _ ≤ t ^ (A / c) := Real.rpow_le_rpow (by positivity) hThetaPowLeT9 (by positivity)
        _ ≤ t ^ (((2 : ℕ) : ℝ) / 40) := by
            apply Real.rpow_le_rpow_of_exponent_le hTGeOne
            rw [div_le_iff₀ hcpos]
            push_cast
            linarith
        _ = b ^ 2 := (hBPow 2).symm
  have hSqrtMGe : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at h1
  set u : ℝ := b⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hBPos
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hbu : b * u = 1 := mul_inv_cancel₀ hBPos.ne'
  have hCUSmall : (4 * C₀ + 1) * u ≤ 1 / 200 := by
    have h1 : 200 * (4 * C₀ + 1) * u ≤ b * u := mul_le_mul_of_nonneg_right hbAux hu0.le
    rw [hbu] at h1
    linarith
  have hB24Eq : (b ^ 24)⁻¹ = u ^ 24 := by rw [hu, inv_pow]
  have hB36Eq : (b ^ 36)⁻¹ = u ^ 36 := by rw [hu, inv_pow]
  have e2 : (b ^ 2)⁻¹ = u ^ 2 := by rw [hu, inv_pow]
  have hB2U24Eq : b ^ 2 * u ^ 24 = u ^ 22 := by
    have h1 : b ^ 2 * u ^ 24 = (b * u) ^ 2 * u ^ 22 := by ring
    rw [h1, hbu]
    ring
  have hU22Le : u ^ 22 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hU36Le : u ^ 36 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hC0Nonneg : 0 ≤ C₀ := by linarith
  have hOLe : o ≤ u ^ 24 := hB24Eq ▸ ho'
  have L1 : C₀ * r ^ 2 * o ≤ 4 * C₀ * u ^ 22 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hRSqLe hC0Nonneg) hOLe hONonneg (by positivity)
    calc C₀ * r ^ 2 * o ≤ C₀ * (4 * b ^ 2) * u ^ 24 := h1
      _ = 4 * C₀ * (b ^ 2 * u ^ 24) := by ring
      _ = 4 * C₀ * u ^ 22 := by rw [hB2U24Eq]
  have hU2Le : u ^ 2 / 200 ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
    have hThetaPowNonneg : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    have h1 : u ^ 2 ≤ Θ ^ (-A) * Real.sqrt M := by
      rw [← e2]
      calc (b ^ 2)⁻¹ ≤ Θ ^ (-A) := hBInvLe
        _ = Θ ^ (-A) * 1 := (mul_one _).symm
        _ ≤ Θ ^ (-A) * Real.sqrt M := mul_le_mul_of_nonneg_left hSqrtMGe hThetaPowNonneg
    linarith
  rw [hTPowEq, hB36Eq]
  have h3 : 4 * C₀ * u ^ 22 ≤ 4 * C₀ * u ^ 3 := mul_le_mul_of_nonneg_left hU22Le (by linarith)
  have h4 : (4 * C₀ + 1) * u ^ 3 = u ^ 2 * ((4 * C₀ + 1) * u) := by ring
  have h5 : u ^ 2 * ((4 * C₀ + 1) * u) ≤ u ^ 2 * (1 / 200) := mul_le_mul_of_nonneg_left hCUSmall (by positivity)
  nlinarith

theorem scaled_stack_cut_bound (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    PrimePowerApproximation.isAdmissible2 sc →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.VanishingWeights sc Q₁ ((WeightSystem.indicatorBelow (g a)).toBoundedStep h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : IntegralProjectivePoint, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y)))
        ((modulus5 : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨C₀, hC0Pos, hC₀⟩ := ZetaTheory.DefectVanishesOn.BandUpperComparison.exists_uniform_graded_flag_bound
  refine ⟨C₀, fun C hC A => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC₀ C hC ce
  refine ⟨max (max c₁ 40) (max ⌈20 * A⌉₊ (40 * ⌈200 * (4 * C₀ + 1)⌉₊)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hS hSt hr1 hrm hmn hD hEta hEtaLe hq' hlq hY hWeighted hRest
    hε0 hkAux4 hD0 hDEstimate hR1 hNonzero hONonneg ho hδ hUnitNondegenerate hScaledSum4 hTRange S Q₀ Q₁ _ _ h1 h2 h3 h4 h5 h6 J R' hOneLeScale4 hRBound8 v hWitness
  have hTNonneg : 0 ≤ sc.T := le_trans (by positivity) hTRange.1
  have hU : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h7 := Real.rpow_nonneg hTNonneg (1 / 1000 : ℝ)
    linarith
  have hInduct := hc₁ c (by omega) Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hS hSt hr1 hrm hmn hD hq' hlq hWeighted hRest
    hD0 hDEstimate hR1 hNonzero hONonneg ho hδ hU S v
  have hh : 0 ≤ 2 / 5 * h := by
    have h7 : 0 ≤ sc.T ^ c := by positivity
    have hTPowBound4 := hS.hPowLeH
    linarith
  rw [Real.coe_toNNReal _ hh]
  have hx1 : 1 < ⌈x⌉₊ := by
    have h7 := hSt.hNBound5
    have hTPowBound4 := hS.scaled_linear_term_le_fourth_pow
    omega
  have hx : (1 : ℝ) < x := by exact_mod_cast Nat.lt_ceil.1 hx1
  have hr : (r : ℝ) ≤ x + 1 := by
    have h7 : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have hTPowBound4 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.scaled_linear_term_le_fourth_pow
    have hCeilLt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hM : 1 ≤ (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) := by
    haveI := hNonzero
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (σ₀ × Fin (r + 1)))
  have hTwentyALeC : 20 * A ≤ c := by
    have h7 := Nat.le_ceil (20 * A)
    have hTPowBound4 : (⌈20 * A⌉₊ : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈20 * A⌉₊ ≤ c)
    linarith
  have hBound := error_le_theta_pow_sqrt_div (C₀ := C₀) (A := A) (N := ⌈200 * (4 * C₀ + 1)⌉₊) hC0Pos hSt.ge hSt.pow_le hS.hundred_le_T hr
    hONonneg ho hM (by omega) hTwentyALeC (Nat.le_ceil _) (by omega)
  exact fun X hX => (hInduct X hX).imp fun _ hu => ⟨hu.1, hu.2.trans hBound⟩

end ZetaTheory.DefectVanishesOn.BranchSpaceBounds
