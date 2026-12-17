/- Reading edition
Combines band approximants and the main approximation hypothesis to obtain grouped profile
estimates with explicit error terms and a reduced valuation threshold.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.N.NormalizedBandFamilyEstimates
public import P.Zeta.S.ScaledProfileApproximantTransfer
public import P.Zeta.B.BandApproximationUpperComparison
public import P.Zeta.S.ScaleParameterMonotonicity
public import P.Zeta.P.ProfileWeightAveragingIdentities
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.B.BoundedProfileEnergyAndNorm
public import P.Zeta.W.WeightSplittingAndTaperedBlocks
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.ProfileRadiusAndCostEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn.BlockApproximation.RadiusAndCostBounds

open Classical

set_option maxHeartbeats 800000 in
theorem exists_grouped_profile_approximation (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, 0 ≤ A → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (side eq e₁ : ℕ) (D R o ε U δ X : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → 1 ≤ x → BandScaleBounds c Θ sc h η (Fintype.card (G × Fin κ)) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → C ≤ Θ →
    1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → HasBandSupport η m g → Nonempty G →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ → κ = ⌈ε₁⁻¹ ^ 2⌉₊ →
    side ≤ eq + 4 * sc.n → (2 : ℝ) ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ 2 ^ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ 2 ^ eq →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ 2 ^ e₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₁ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α, WeightSystem.wt (WeightSystem.indicatorBelow (g α)) η m 0 (topScaleIndex η)) * (side * Real.log 2) +
      h * Fintype.card (G × Fin κ) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    BandExpansionData w sc h η (G × Fin κ) g (2 ^ side) D R o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (ProfileComparisonData w sc h η ((G × Fin κ) × Fin (r + 1)) (2 ^ eq) (2 ^ e₁)
      (fun α => weightedBandProfile r (g α.1) α.2) (fun α => auxiliaryBandProfile r η ⌊Real.log ε₁ / η⌋ α.2) (1 / 2) (1 / 2)
      (h * (∑ α : (G × Fin κ) × Fin (r + 1), WeightSystem.wt (weightedBandProfile r (g α.1) α.2) η m 0 (topScaleIndex η)) *
          (eq * Real.log 2) +
        C * h * Fintype.card ((G × Fin κ) × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ)))
      (C * Real.sqrt ((m + 1) * Fintype.card ((G × Fin κ) × Fin (r + 1))))
      (C * ε + C * r ^ 2 * o + Θ ^ (-A)) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) (C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + PrimePowerApproximation.lowDigitSum sc 9)
      (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T)) := by
  obtain ⟨cTwo, C₂, hCtwoSpec, hK2⟩ := wittInputs_pushed hH
  obtain ⟨ceThree, hThree⟩ := exists_scaled_profile_approximant hH hT
  obtain ⟨cFour, hKLower⟩ := main_approximation_assembly hH hT
  refine ⟨max cTwo (max ceThree cFour), fun ce hce => ?_⟩
  have hCeTwoLe : cTwo ≤ ce := le_trans (le_max_left _ _) hce
  have hCeThreeLe : ceThree ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have hCeFourLe : cFour ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  obtain ⟨c₂, hC2Spec⟩ := hK2 ce hCeTwoLe
  obtain ⟨C₃, hCThreeSpec, hC3Spec⟩ := hThree ce hCeThreeLe
  obtain ⟨C₄, hC4Spec, c₄, k_bound_of_segment_outputs⟩ := hKLower ce hCeFourLe
  obtain ⟨C', hC2Le, hC3LeCPrime, hC4LeCPrime⟩ : ∃ C' : ℝ, C₂ ≤ C' ∧ C₃ ≤ C' ∧ C₄ ≤ C' :=
    ⟨max C₂ (max C₃ C₄), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hOneLeC : 1 ≤ C' := le_trans hCtwoSpec hC2Le
  refine ⟨3 * C' + 8, by linarith, fun C hC A hA => ?_⟩
  obtain ⟨c₃, segment_output_bounds⟩ := hC3Spec A
  refine ⟨8 * (c₂ + c₃ + c₄), fun c hc => ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ side eq e₁ D R o ε U δ X hSE hx hSt hStAux hStBound hr hrm hmn hg hG hε₁ hEpsAux
    hCardLeTheta hκ hNValid hPowerBound15 hLogPowBound hq' hQLower4 hq₁ hQOneScale hR1 hRBound15 hD0 hDT hX hDLe10 hONonneg ho hε0 hkAux4 hδ hUnitNondegenerate hScaledSum4 S
  have hΘ : 100 ≤ Θ := hSt.ge
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hThetaOne : 1 ≤ Θ := by linarith
  have hFirst : 1 ≤ sc.T := le_trans (one_le_pow₀ hThetaOne) hSt.pow_le
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hFirst) hSE.hPowLeH
  have hη := hSt.hEtaPos7
  have hStSpec := hSt.scaleEta_pos_le_one
  have hMulT : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) hOneLeH
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hFirst
  have hLogTLe : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log (by linarith) hMulT) hSt.hT
  have hKappaPos : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hε₁) 2)
  haveI hNonzero : Nonempty (G × Fin κ) := by obtain ⟨gElem⟩ := hG; exact ⟨(gElem, ⟨0, hKappaPos⟩)⟩
  have hCardPos : (1 : ℝ) ≤ Fintype.card (G × Fin κ) := by exact_mod_cast Fintype.card_pos
  have hNamesLeTheta : (Fintype.card (G × Fin κ) : ℝ) ≤ Θ := hSt.names
  have hcard : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card (G × Fin κ) * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLogTwoLe : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hThreePowLeSide : (3 : ℝ) ^ r ≤ 2 ^ side := by
    have a1 : (1 : ℝ) ≤ 2 ^ eq := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hFirst
    have hSquareLower : (0 : ℝ) ≤ 3 ^ r := by positivity
    calc (3 : ℝ) ^ r ≤ 2 ^ eq * 3 ^ r := le_mul_of_one_le_left hSquareLower a1
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) a3
      _ ≤ 2 ^ side := hPowerBound15
  have hOneLeLogThree : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have hrLeTheta : (r : ℝ) ≤ Θ := by
    have a := Real.log_le_log (by positivity) hThreePowLeSide
    rw [Real.log_pow, Real.log_pow] at a
    have b : (r : ℝ) * 1 ≤ r * Real.log 3 := mul_le_mul_of_nonneg_left hOneLeLogThree (Nat.cast_nonneg r)
    linarith
  have hCPrimeLeTheta : C' ≤ Θ := by linarith
  have hThetaLeScaled : Θ ≤ C' * Θ ^ 7 := by
    have a : Θ ≤ Θ ^ 7 := by
      calc Θ = Θ ^ 1 := (pow_one _).symm
        _ ≤ Θ ^ 7 := pow_le_pow_right₀ hThetaOne (by norm_num)
    have b : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) hOneLeC
    linarith
  have hCThetaNonneg : 0 ≤ C' * Θ ^ 7 := by linarith
  have hCThetaLe : C' * Θ ^ 7 ≤ Θ ^ 8 := by
    calc C' * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hCPrimeLeTheta (by positivity)
      _ = Θ ^ 8 := by ring
  have hN2 : ((Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
    rw [hcard]; push_cast
    have a : (Fintype.card (G × Fin κ) : ℝ) * ((r : ℝ) + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hNamesLeTheta (by linarith) (by positivity) hThetaNonneg
    have b : Θ ≤ Θ ^ 2 := le_self_pow₀ hThetaOne (by norm_num)
    linarith only [a, b]
  have hCPrime : ∀ c' : ℕ, 8 * c' ≤ c →
      BandScaleBounds c' (C' * Θ ^ 7) sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) := by
    intro c' hc'
    refine ⟨by linarith, ?_, ?_, by linarith [hSt.eta], by linarith [hSt.hSymm], by linarith [hSt.hT], hη, hStSpec,
      hSt.hNBound5⟩
    · calc (C' * Θ ^ 7) ^ c' ≤ (Θ ^ 8) ^ c' := pow_le_pow_left₀ hCThetaNonneg hCThetaLe c'
        _ = Θ ^ (8 * c') := by rw [← pow_mul]
        _ ≤ Θ ^ c := pow_le_pow_right₀ hThetaOne hc'
        _ ≤ sc.T := hSt.pow_le
    · have a : Θ ^ 3 ≤ Θ ^ 7 := pow_le_pow_right₀ hThetaOne (by norm_num)
      have b : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
          _ = Θ ^ 3 := by ring
      have d : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) hOneLeC
      linarith
  have hCutOutMono : ∀ c' : ℕ, c' ≤ c → ProfileFamilyConstruction.ProfileScaleHypotheses ce c' B x sc h := fun c' hc' => SieveParams.IndexSize.scaleParameters_mono hx hc' hSE
  have hP0 : 0 ≤ 2 / 5 * h * C' * Θ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (pow_nonneg hThetaNonneg 6)
  obtain ⟨encodedPolynomialBound, hEncLower, hEncUpper⟩ : ∃ encodedPolynomialBound : ℕ, 2 / 5 * h * C' * Θ ^ 6 ≤ encodedPolynomialBound ∧ (encodedPolynomialBound : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1 :=
    ⟨⌈2 / 5 * h * C' * Θ ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hP0).le⟩
  have hLogSideNonneg : 0 ≤ Real.log ((2 ^ side : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have hLogSideLeTheta : Real.log ((2 ^ side : ℕ) : ℝ) ≤ Θ := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [Real.log_pow]; exact hLogPowBound
  have hlq : Real.log ((2 ^ side : ℕ) : ℝ) ≤ C' * Θ ^ 7 := le_trans hLogSideLeTheta hThetaLeScaled
  have hrc : ∀ exponent14 : ℝ, 1 ≤ exponent14 → exponent14 ≤ C' →
      exponent14 * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log ((2 ^ side : ℕ) : ℝ)) *
          Real.log sc.T) * (2 / 5 * h) ≤ encodedPolynomialBound ∧ (encodedPolynomialBound : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ exponent14 := fun exponent14 h1 h2 =>
    rounded_radius_bounds h1 h2 hΘ hOneLeH (Nat.cast_nonneg r) hrLeTheta (by linarith) hRBound15 (Nat.cast_nonneg _) hN2 hLogSideNonneg hLogSideLeTheta hLogTNonneg
      hLogTLe hEncLower hEncUpper
  have hEqLeSide : ((2 ^ eq : ℕ) : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ ((2 ^ side : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; exact hPowerBound15
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hc₂ : c₂ ≤ c := by omega
  have hc₃ : c₃ ≤ c := by omega
  have hc₄ : c₄ ≤ c := by omega
  have hPowMono : ∀ c' : ℕ, c' ≤ c → (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := fun c' hc' =>
    pow_le_pow_right₀ (le_trans hFirst hMulT) hc'
  obtain ⟨hSideEstimate, -, hSideAux, hSideConclusion⟩ := hC2Spec (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) encodedPolynomialBound D R o ε
    U δ (hCutOutMono c₂ hc₂) (hCPrime c₂ (by omega)) hr hrm hmn hg hEqLeSide hlq (hrc C₂ hCtwoSpec hC2Le).1 (hrc C₂ hCtwoSpec hC2Le).2 hD0
    hDT hR1 hNonzero hONonneg ho hδ hUT S
  have hEqPowLower : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ (3 * sc.n)) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (hPowMono c₃ hc₃) hY) hq'
    · have : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) eq]
  obtain ⟨hSegmentBound, hOutputBound⟩ := segment_output_bounds (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) encodedPolynomialBound D R o ε U δ
    (hCutOutMono c₃ hc₃) (hCPrime c₃ (by omega)) hr hrm hmn hg hη hStSpec hEqLeSide hlq hEqPowLower (hrc C₃ hCThreeSpec hC3LeCPrime).1
    (hrc C₃ hCThreeSpec hC3LeCPrime).2 hε0 hkAux4 hD0 hDT hR1 hNonzero hONonneg ho hδ hUnitNondegenerate hScaledSum4 S
  have hC4Le : C₄ ≤ C := by linarith
  have hOneLeKR : (1 : ℝ) ≤ ((κ * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hEOneProductBound : ((2 ^ e₁ : ℕ) : ℝ) * C₄ ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C₄) * sc.T ^ (2 * c₄) ≤
      ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : C₄ ^ (2 * r) ≤ C ^ (2 * r) := pow_le_pow_left₀ (by linarith) hC4Le _
    have a2 : ((κ * r : ℕ) : ℝ) ^ (2 * C₄) ≤ ((κ * r : ℕ) : ℝ) ^ (2 * C) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeKR (by linarith)
    have a3 : sc.T ^ (2 * c₄) ≤ sc.T ^ (2 * c) := pow_le_pow_right₀ hFirst (by omega)
    refine le_trans ?_ hQLower4
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) a3
      (by positivity) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
  have hEOneEpsLower : (C₄ / ε₁) ^ (2 * r) * sc.T ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : (C₄ / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hε₁.le) (div_le_div_of_nonneg_right hC4Le hε₁.le) _
    refine le_trans (mul_le_mul a1 (pow_le_pow_right₀ hFirst hc₄) (by positivity) ?_) hq₁
    exact pow_nonneg (div_nonneg (by linarith) hε₁.le) _
  have hEOneYLower : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (hPowMono c₄ hc₄) hY) hQOneScale
    · have : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) e₁]
  have hApply := k_bound_of_segment_outputs (C' * Θ ^ 7) B x w sc h η m r G κ g ε₁ (2 ^ side) (2 ^ eq) (2 ^ e₁) encodedPolynomialBound D R o ε U δ
    (hCutOutMono c₄ hc₄) (hCPrime c₄ (by omega)) hr hrm hmn hg hη hStSpec hG hε₁ hEpsAux (le_trans hCardLeTheta hThetaLeScaled) hκ hEqLeSide hlq hEOneProductBound
    hEOneEpsLower hEOneYLower (hrc C₄ hC4Spec hC4LeCPrime).1 (hrc C₄ hC4Spec hC4LeCPrime).2 hD0 hDT hR1 hONonneg ho hδ hUT S
  have hUnselectedLe : familyNorm S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card (G × Fin κ)) :=
    profile_expansion_norm_le hη (by linarith) hFirst hg hε0 S
  have hUnselectedNonneg : 0 ≤ familyNorm S.st.y := by
    unfold familyNorm
    split_ifs
    · exact dist_nonneg
    · exact le_refl 0
  have hRpowLe : (C' * Θ ^ 7) ^ (-A) ≤ Θ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hThetaLeScaled (by linarith)
  have hSqrtCardNonneg : 0 ≤ Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1))) := Real.sqrt_nonneg _
  have hro : 0 ≤ (r : ℝ) ^ 2 * o := mul_nonneg (by positivity) hONonneg
  have hC2Le2 : C₂ ≤ C := by linarith
  have hC3Le : C₃ ≤ C := by linarith
  refine ⟨⟨normalizedBandFamily r S.st.y (2 ^ eq) (Real.toNNReal (2 / 5 * h)) encodedPolynomialBound, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine pathApprox_mono hSideEstimate ?_ ?_ ?_
    · have a1 : (encodedPolynomialBound : ℝ) / (2 / 5 * h) ≤ C' * Θ ^ 6 + 5 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have a2 : C' * Θ ^ 6 ≤ Θ ^ 7 := by
        calc C' * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hCPrimeLeTheta (by positivity)
          _ = Θ ^ 7 := by ring
      have a3 : Θ ^ 7 + 5 ≤ Θ ^ 8 := by
        have b1 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
        have b2 : 1 ≤ Θ ^ 7 := one_le_pow₀ hThetaOne
        have first_index_card_le_two_pow_T : Θ ^ 8 = Θ * Θ ^ 7 := by ring
        linarith
      have hSquareLower : Θ ^ 8 ≤ Θ ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hThetaOne (by push_cast; linarith)
      linarith
    · have hWtNonneg : 0 ≤ ∑ α : G × Fin κ, WeightSystem.wt (WeightSystem.indicatorBelow (g α)) η m 0 (topScaleIndex η) :=
        Finset.sum_nonneg fun α _ => wt_nonneg _ hη.le _ _ _
      have hWtSumEq : (∑ α : (G × Fin κ) × Fin (r + 1), WeightSystem.wt (weightedBandProfile r (g α.1) α.2) η m 0 (topScaleIndex η)) =
          ((r : ℝ) + 1) / 2 * ∑ α : G × Fin κ, WeightSystem.wt (WeightSystem.indicatorBelow (g α)) η m 0 (topScaleIndex η) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => sum_wt_eq_avg_indicator_wt η m r hr (g α) (hg.1 α) 0 (topScaleIndex η)
      have hW : ∑ α : G × Fin κ, WeightSystem.wt (WeightSystem.indicatorBelow (g α)) η m 0 (topScaleIndex η) ≤
          (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
        have hk : (0 : ℤ) ≤ topScaleIndex η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
        have e1 := exp_cutoff_mul_eta_le_two hη hStSpec
        calc ∑ α : G × Fin κ, WeightSystem.wt (WeightSystem.indicatorBelow (g α)) η m 0 (topScaleIndex η) ≤ ∑ _α : G × Fin κ, (sc.n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              have a := wt_le_mul_exp_sub_one (WeightSystem.indicatorBelow (g α))
                (fun j k => by unfold WeightSystem.indicatorBelow; split_ifs <;> simp) hη.le m hk
              have b := mul_le_mul_of_nonneg_left
                (by linarith : Real.exp (((topScaleIndex η : ℤ) : ℝ) * η) - 1 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
              linarith
          _ = (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hs : side * Real.log 2 ≤ eq * Real.log 2 + 4 * sc.n * Real.log 2 := by
        have a : (side : ℝ) ≤ eq + 4 * sc.n := by exact_mod_cast hNValid
        have b := mul_le_mul_of_nonneg_right a hLogTwoNonneg
        linarith
      have htc : sc.T ^ c₂ ≤ h := le_trans (pow_le_pow_right₀ hFirst hc₂) hSE.hPowLeH
      have hHNonneg : 0 ≤ h := by linarith
      have hC2Nonneg : 0 ≤ C₂ := by linarith
      have hC2AddLe : C₂ + 3 ≤ C := by linarith
      have H := weighted_pair_cost_le hHNonneg hWtNonneg hWtSumEq hW hDLe10 hs hLogTwoNonneg hLogTwoLe hX hr hrn (Nat.cast_nonneg m) hmn hCardPos
        hε0 hkAux4 hUnselectedNonneg hUnselectedLe hC2Nonneg hC2AddLe htc
      refine le_trans H (le_of_eq ?_)
      rw [hcard]; push_cast; ring
    · have := mul_le_mul_of_nonneg_right hC2Le2 hro
      linarith
  · have a1 := norm_add_one_le_sqrt_product (Nat.cast_nonneg m) hCardPos hkAux4 hUnselectedLe
    have e2 : Real.sqrt ((m + 1) * (Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) =
        Real.sqrt (m + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      rw [hcard]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [e2]
    have hsr : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have b1 : Real.sqrt (r : ℝ) * (familyNorm S.st.y + 1) ≤
        Real.sqrt ((r : ℝ) + 1) * (3 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card (G × Fin κ))) :=
      mul_le_mul hsr a1 (by linarith) (Real.sqrt_nonneg _)
    have b2 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ C₂)
    have first_index_card_le_two_pow_T : 0 ≤ Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      positivity
    have hMulLe := mul_le_mul_of_nonneg_right (by linarith : 3 * C₂ ≤ C) first_index_card_le_two_pow_T
    linarith
  · obtain ⟨ζ, hζ, hn⟩ := hSegmentBound
    refine ⟨ζ, hζ, fun idx hIdx => le_trans (hn idx hIdx) ?_⟩
    have c1 : C₃ * ε ≤ C * ε := mul_le_mul_of_nonneg_right hC3Le hε0
    have c2 := mul_le_mul_of_nonneg_right hC3Le hro
    exact mul_le_mul_of_nonneg_right (by linarith) hSqrtCardNonneg
  · refine WeightedStepFiberCompatibility.dominance_mono_upper_error ?_ ?_ hOutputBound
    · have a : C₃ * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right hC3Le (Nat.cast_nonneg _)
      have b : (c₃ : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc₃) hLogTNonneg
      linarith
    · have a : C₃ * δ ≤ C * δ := mul_le_mul_of_nonneg_right hC3Le hδ
      have b := mul_le_mul_of_nonneg_right hC3Le hro
      linarith
  · intro ζ₁ hζ₁
    refine le_mono_error2 (hApply ζ₁ hζ₁) (mul_le_mul_of_nonneg_right ?_ hSqrtCardNonneg)
    have d1 := mul_le_mul_of_nonneg_right hC4Le (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3 * Real.sqrt ε₁)
    have d2 := mul_le_mul_of_nonneg_right hC4Le hro
    linarith
  · exact asympMonotone_mono hSideConclusion le_rfl (div_le_div_of_nonneg_right hC2Le2 (by linarith))

end ZetaTheory.DefectVanishesOn.BlockApproximation
