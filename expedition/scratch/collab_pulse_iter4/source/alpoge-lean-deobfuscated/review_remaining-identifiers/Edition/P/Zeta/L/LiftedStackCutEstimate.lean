/- Reading edition
Shows cut estimates transfer along zero-error control with larger radius and offset,
proves root bounds from power bounds, and assembles a cut estimate for lifted descending
stacks with error Θ^(−A)√card/200.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.W.WeightedVanishingWeightsComparison
public import P.Zeta.C.ControlledApproximationStability
public import P.ZeroEstimates.S.ScalingParameterInequalitiesPart2


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BranchSpaceBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.ProjectiveLineShells

open Classical

private theorem cut_mono_of_controlled {w : Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {R R' o o' e : ℝ}
    (h : HasUniformBoundedApproximation y R o) (hn : ControlledApprox y' y e) (he : e ≤ 0) (hR : R ≤ R') (ho : o ≤ o') : HasUniformBoundedApproximation y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu
    refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt hR ha)⟩
    rw [← h1]
    exact u.anti (by linarith)
  · have h3 := hn X hX
    linarith [dist_triangle u (y.Y X) (y'.Y X), dist_comm (y.Y X) (y'.Y X)]

private theorem le_rpow_one_div_of_pow_le3 {y T : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hT : y ^ k ≤ T) :
    y ≤ T ^ ((1 : ℝ) / k) := by
  calc y = (y ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hk).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hy k) hT (by positivity)
    _ = T ^ ((1 : ℝ) / k) := by rw [one_div]

theorem lifted_stack_cut_bound (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ,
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
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (descendingWeightedStack r (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData))))
        (((Fintype.card σ₀ * R' : ℕ) : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨2000 + 243 * (⌈|A|⌉₊ + 2), fun c hc => ?_⟩⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hs hst hr1 hrm hmn hDepthPos hEta hEtaLe hqScale hLogQBound hq'
    hEncodedGe hEncodedLe2 hε0 hkAux4 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hδ hUnitNondegenerate hScaledSum4 hScaled8 S Q₀ Q₁ _ _ hQPos9 hPrimeParameterBound hLowerBound25 hLogYLe5 hLog2 hLogBound28 J R'
    hOneLeScale4 hRBound8 v hWitness
  haveI := hNonzero
  have hc1 : 2000 ≤ c := le_trans (Nat.le_add_right 2000 _) hc
  have hCeilAbsMulLeC : (⌈|A|⌉₊ + 2) * 243 ≤ c := by
    rw [mul_comm]
    exact le_trans (Nat.le_add_left _ _) hc
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) hc1)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hst.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneLeTheta hk).trans hst.pow_le
  have hThetaSqLeTRpow : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T := by
      rw [← pow_mul, show 2 * 1000 = 2000 by norm_num]
      exact hThetaPowLeT 2000 hc1
    have h2 := le_rpow_one_div_of_pow_le3 (k := 1000) (by norm_num) (pow_nonneg hThetaNonneg 2) h1
    rwa [show ((1000 : ℕ) : ℝ) = 1000 by norm_num] at h2
  have hThetaAddFourLeSq : Θ + 4 ≤ Θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hHundredLeTheta hThetaNonneg
    rw [sq]
    linarith
  have hσ1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos
  have hMr : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h2 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    exact le_mul_of_one_le_left h2 h1
  have hCardNamesLeTheta : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hst.names
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> norm_num [nodeWeight]
  have hρ : ((nodeWeight v : ℝ≥0) : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    push_cast
    linarith
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    rintro u rfl
    rcases hWitness with h | h | h
    · cases h
      norm_num
    · cases h
      norm_num
    · cases h
  have hY : (1 : ℝ) ≤ sc.Y := by
    have := (ZeroEstimates.ScalingConsequences.lo_le_Y_and_seven_le_Y sc).2
    linarith
  have hYNonneg : (0 : ℝ) ≤ sc.Y := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := by
    have h1 : sc.T ^ c ≤ h := hs.hPowLeH
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
    linarith
  have hhPos : (0 : ℝ) < h := by linarith
  have hhLeHTPow : h ≤ (h * sc.T) ^ c := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right hhPos.le hOneLeT
    have h2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
    exact h1.trans (le_self_pow₀ h2 hc0)
  have hTenYPowTLeTauQZero : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ := by
    have hτ : sc.T * h⁻¹ ≤ sc.τ := hs.tauLower
    have hTenLeTPowTen : (10 : ℝ) ≤ sc.T ^ 10 := by
      have := le_self_pow₀ hOneLeT (by norm_num : (10 : ℕ) ≠ 0)
      linarith
    have hYPowLeTriplePow : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hY (Nat.le_mul_of_pos_left _ (by norm_num))
    have hYTriplePowNonneg : (0 : ℝ) ≤ sc.Y ^ (3 * sc.n) := pow_nonneg hYNonneg _
    have hYPowMulHLeQPrime : sc.Y ^ (3 * sc.n) * h ≤ q' := le_trans (mul_le_mul_of_nonneg_left hhLeHTPow hYTriplePowNonneg) hq'
    have hYPowHTPowLeQZero : sc.Y ^ (3 * sc.n) * h * sc.T ^ 10 ≤ Q₀ :=
      le_trans (mul_le_mul_of_nonneg_right hYPowMulHLeQPrime (pow_nonneg hTPos.le 10)) hQPos9
    have h1 : 10 * sc.Y ^ sc.n ≤ sc.T ^ 10 * sc.Y ^ (3 * sc.n) :=
      mul_le_mul hTenLeTPowTen hYPowLeTriplePow (pow_nonneg hYNonneg _) (pow_nonneg hTPos.le 10)
    have hTMulInvHNonneg : 0 ≤ sc.T * h⁻¹ := mul_nonneg hTPos.le (inv_nonneg.mpr hhPos.le)
    calc 10 * sc.Y ^ sc.n * sc.T ≤ (sc.T ^ 10 * sc.Y ^ (3 * sc.n)) * sc.T := mul_le_mul_of_nonneg_right h1 hTPos.le
      _ = sc.T * (sc.Y ^ (3 * sc.n) * sc.T ^ 10) := by ring
      _ = (sc.T * h⁻¹) * (sc.Y ^ (3 * sc.n) * h * sc.T ^ 10) := by
        field_simp
      _ ≤ sc.τ * Q₀ := mul_le_mul hτ hYPowHTPowLeQZero (by positivity) (by linarith [sc.tauPos])
  have hE := GradedFlag.pushed_family_witt_filtered (Q := fun _ : σ₀ × Fin (r + 1) => Q₁)
    (Q' := fun _ : σ₀ × Fin (r + 1) => Q₀) hScaled8 v hv' 0 (nodeWeight v) hρ (fun α => J α.1) (fun _ => hTenYPowTLeTauQZero)
    (fun _ => hLogBound28) hnm
  have hN := (GradedFlag.controlledApprox_pushed (q' := fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
    (ShiftedGridComparison.weightedStack_weights_controlledApprox w r J)).smul (nodeWeight v)
  refine cut_mono_of_controlled hE hN (by simp) ?_ ?_
  ·
    have hTwoFifthsHPos : 0 < 2 / 5 * h := by linarith
    rw [Real.coe_toNNReal _ hTwoFifthsHPos.le, le_div_iff₀ hTwoFifthsHPos]
    push_cast
    have hσ : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have hRPrimeNonneg : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
    have h1 := le_mul_of_one_le_left hRPrimeNonneg hσ
    have h2 : sc.G ^ 2 * (2 / 5 * h) = 2 / 5 * h * sc.G ^ 2 := mul_comm _ _
    linarith
  ·
    have hThetaNestedPowLeT : (Θ ^ (⌈|A|⌉₊ + 2)) ^ 243 ≤ sc.T := by
      rw [← pow_mul]
      exact hThetaPowLeT _ hCeilAbsMulLeC
    have hThetaPowAux := le_rpow_one_div_of_pow_le3 (k := 243) (by norm_num) (pow_nonneg hThetaNonneg _) hThetaNestedPowLeT
    have hLowDigitSumFiveEq : PrimePowerApproximation.lowDigitSum sc 5 = (sc.T ^ ((1 : ℝ) / ((243 : ℕ) : ℝ)))⁻¹ := by
      unfold PrimePowerApproximation.lowDigitSum
      rw [Real.rpow_neg hTPos.le]
      norm_num
    have hThetaRpowPos : 0 < Θ ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hA : Θ ^ A * 200 ≤ Θ ^ (⌈|A|⌉₊ + 2) := by
      have h1 : Θ ^ A ≤ Θ ^ (⌈|A|⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hOneLeTheta ((le_abs_self A).trans (Nat.le_ceil _))
      have h2 : (200 : ℝ) ≤ Θ ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right hHundredLeTheta hThetaNonneg
        rw [sq]
        linarith
      rw [pow_add]
      exact mul_le_mul h1 h2 (by norm_num) (pow_nonneg hThetaNonneg _)
    have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have hThetaCeilPowPos : 0 < Θ ^ (⌈|A|⌉₊ + 2) := pow_pos (by linarith) _
    rw [hLowDigitSumFiveEq, Real.rpow_neg hThetaNonneg]
    have hfin : (Θ ^ A * 200)⁻¹ ≤ (Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200 := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr hThetaRpowPos.le) hM1) (by norm_num)
    exact ((inv_anti₀ hThetaCeilPowPos hThetaPowAux).trans (inv_anti₀ (mul_pos hThetaRpowPos (by norm_num)) hA)).trans hfin

end ZetaTheory.DefectVanishesOn.BranchSpaceBounds
