/- Reading edition
Bounds the error terms in the level reduction under the scale and cardinality hypotheses.
With C = 70 + 2√K, the bounds compare the full index set to its positive-level part and
leave room for the reduced cutoff.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.F.FrameAndModulusSetup
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.L.LevelIndicatorProfileIsAdmissible
public import P.Zeta.S.ScaleParameterBudgetInequalities
public import P.Zeta.M.MainTermBudgetComparison
public import P.Zeta.E.ErrorAbsorptionNumericLemmas

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly.AuxiliaryEstimates7

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

theorem exists_uniform_band_parameter_bounds : ∀ c₀ : ℕ, ∃ threshold3 : ℕ, ∀ kappa45 : ℝ, 0 < kappa45 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce →
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → sc.n = n → BandScaleBounds c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → UnitIntervalModel η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ kappa45 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    (0 ≤ o + sc.T ^ (-(19 / 20 : ℝ)) ∧ o + sc.T ^ (-(19 / 20 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + PrimePowerApproximation.lowDigitSum sc 5 ∧ 2 * ε + PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 ∧ 0 ≤ 2 * δ + PrimePowerApproximation.lowDigitSum sc 5 ∧ N * D ≤ h * sc.T) ∧
      (1 ≤ (Θ ^ 5 * Real.sqrt N) ∧ (Θ ^ 5 * Real.sqrt N) ≤ sc.T ∧ 0 ≤ (N * D + h) ∧ (N * D + h) ≤ h * sc.T ∧ 0 ≤ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ (2 * ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) ∧ (2 * ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      (N * D + h) - N * ∑ i : σ₀, totalProfileMass sc.n ((WeightSystem.indicatorBelow (g (Sum.inr i))).toBoundedStep h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * ∑ i : σ₀, totalProfileMass sc.n ((WeightSystem.indicatorBelow (g (Sum.inr i))).toBoundedStep h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) + sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N * D - N * h * (∑ i : σ₀, WeightSystem.wt (WeightSystem.indicatorBelow (g (Sum.inr i))) η m 0 (topScaleIndex η)) * (side * Real.log 2) +
          C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N ∧
      (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      ((2 * ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) ≤
        (C * ε + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      (2 * δ + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N)) ≤
        (C * δ + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T ∧
      0 ≤ (side * Real.log 2) ∧ 0 ≤ Real.log sc.T := by
  intro c₀
  refine ⟨0, fun kappa45 hKc => ⟨70 + 2 * Real.sqrt kappa45, by linarith [Real.sqrt_nonneg kappa45], fun ce _ =>
    ⟨max (2 * c₀ + 1) (max 20000 ⌈1000 * Real.sqrt kappa45⌉₊), fun c hc => ?_⟩⟩⟩
  intro Θ B x sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hSE hsn hSBasic hcLarge hmn hJoin hgm hSmall hSecond hTBound hFinal
    hNValid hEta10 hD hNDLeHalfHT hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix
  subst hsn
  have hcGe : 20000 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc₀ : 2 * c₀ + 1 ≤ c := (le_max_left _ _).trans hc
  have hcSqrt : 1000 * Real.sqrt kappa45 ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hΘ := hSBasic.ge
  have hPowLe := hSBasic.pow_le
  have hThetaLeT2 := hSBasic.hEtaPos7
  have hHundredLeT : (100 : ℝ) ^ c ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hΘ c).trans hPowLe
  have hOneLeT : 1 ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans hHundredLeT
  have hTPos : 0 < sc.T := by linarith
  have hh := hSE.hPowLeH
  have hOneLeH : 1 ≤ h := (one_le_pow₀ hOneLeT).trans hh
  have hLogTLe : Real.log sc.T ≤ Θ := by
    refine le_trans (Real.log_le_log hTPos ?_) hSBasic.hT
    nlinarith
  have hx : 1 < x := by
    by_contra hx
    push_neg at hx
    have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
    have := hSE.scaled_linear_term_le_fourth_pow
    have := hSBasic.hNBound5
    omega
  have hxLe : x ≤ sc.T ^ (1 / (c : ℝ)) := by
    have hc0 : c ≠ 0 := by omega
    calc x = (x ^ c) ^ (1 / (c : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hc0]
      _ ≤ sc.T ^ (1 / (c : ℝ)) := Real.rpow_le_rpow (by positivity) hSE.hundred_le_T (by positivity)
  have hnLe : (sc.n : ℝ) ≤ 2 * sc.T ^ (1 / (c : ℝ)) := by
    have h1 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hSE.scaled_linear_term_le_fourth_pow
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set z : ℝ := (side : ℝ) * Real.log 2 with hz
  have hSideGeOne : 1 ≤ side := by
    by_contra hs
    have hZNonneg3 : z = 0 := by rw [hz, show side = 0 by omega]; simp
    rw [hZNonneg3, Real.zero_rpow (by norm_num)] at hEta10
    linarith
  have hLogTwoLeZ : Real.log 2 ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast hSideGeOne)
  have hZNonneg3 : 0 ≤ z := (Real.log_nonneg (by norm_num)).trans hLogTwoLeZ
  have hM1 : 1 ≤ (Fintype.card (σ₁ ⊕ σ₀) : ℝ) := by
    have : 0 < Fintype.card (σ₁ ⊕ σ₀) := Fintype.card_pos
    exact_mod_cast this
  have hM₁ : 1 ≤ (Fintype.card σ₁ : ℝ) := by
    have : 0 < Fintype.card σ₁ := Fintype.card_pos
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ (by linarith)).trans hSecond
  set S : ℝ := ∑ i : σ₀, WeightSystem.wt (WeightSystem.indicatorBelow (g (Sum.inr i))) η m 0 (topScaleIndex η) with hSEq3
  have hwt : ∀ i : σ₀, 0 ≤ WeightSystem.wt (WeightSystem.indicatorBelow (g (Sum.inr i))) η m 0 (topScaleIndex η) ∧
      WeightSystem.wt (WeightSystem.indicatorBelow (g (Sum.inr i))) η m 0 (topScaleIndex η) ≤ m := fun i =>
    ZetaTheory.SieveParams.Sieve.top_window_weight_bounds hThetaLeT2 (hSBasic.scaleEta_pos_le_one.trans (by norm_num)) fun j k => by
      simp only [WeightSystem.indicatorBelow]; split_ifs <;> norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).1
  have hSM : S ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
    calc S ≤ ∑ _i : σ₀, (m : ℝ) := Finset.sum_le_sum fun i _ => (hwt i).2
      _ = Fintype.card σ₀ * m := by simp
      _ ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
          have h1 : Fintype.card σ₀ ≤ Fintype.card (σ₁ ⊕ σ₀) := by rw [Fintype.card_sum]; omega
          have h2 : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
          exact mul_le_mul (by exact_mod_cast h1) h2 (by positivity) (by positivity)
  have hSumEq : ∑ i : σ₀, totalProfileMass sc.n ((WeightSystem.indicatorBelow (g (Sum.inr i))).toBoundedStep h η) = h * S := by
    rw [hSEq3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ZetaTheory.SieveParams.Sieve.decreasing_sum_eq_wt (by linarith) hThetaLeT2 hmn
      (within_bounds_of_height_support hThetaLeT2 (hgm _) (hJoin _))
  have hLogSide : Real.log ((2 ^ side : ℕ) : ℝ) = z := by
    rw [hz, Nat.cast_pow, Real.log_pow]; norm_num
  have hLogFive : Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) = 5 * sc.n * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hLogSideN : Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) = z + 2 * sc.n * Real.log 2 := by
    rw [hz, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hCastMul : (((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ)) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    push_cast; ring
  have hCardProdFin : ((Fintype.card (σ₁ × Fin N) : ℕ) : ℝ) = (Fintype.card σ₁ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardSumProdFin : ((Fintype.card ((σ₁ ⊕ σ₀) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hLogSide, hLogFive, hLogSideN, ← Finset.sum_mul, hSumEq, hCastMul, hCardProdFin, hCardSumProdFin]
  simp only [PrimePowerApproximation.lowDigitSum]
  have hBound := ScaleBudget.scale_parameter_budget (n := sc.n) (M := Fintype.card (σ₁ ⊕ σ₀)) hcGe hHundredLeT hΘ hPowLe hh hN1 hTBound
    hSBasic.names hLogTLe hFinal hnLe hD hNDLeHalfHT hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate
  have PB := ScaleBudget.main_term_budget_le (c₀ := c₀) (M := Fintype.card (σ₁ ⊕ σ₀)) (C := 70 + 2 * Real.sqrt kappa45)
    hcGe hc₀ hHundredLeT hΘ hPowLe hh hN1 hTBound hM1 hSBasic.names hLogTwoLeZ hFinal hnLe hcLarge hD hNDLeHalfHT hε0 hkAux4 hS0 hSM
    (by linarith [Real.sqrt_nonneg kappa45])
  have hSplit := ScaleBudget.combined_radius_error_bounds (M := Fintype.card (σ₁ ⊕ σ₀)) (M₁ := Fintype.card σ₁)
    (C := 70 + 2 * Real.sqrt kappa45) hcGe hHundredLeT hΘ hPowLe hN1 hSBasic.names hM₁ hKc hSmall hLogTLe hε0 hδ
    (by linarith [Real.sqrt_nonneg kappa45]) (by linarith [Real.sqrt_nonneg kappa45]) hcSqrt
  exact ⟨hBound.1, hBound.2.1, hBound.2.2.1, hBound.2.2.2.1, PB.1, PB.2, hSplit.1, hBound.2.2.2.2.1, hSplit.2.1, hSplit.2.2,
    hBound.2.2.2.2.2.1, hZNonneg3, hBound.2.2.2.2.2.2⟩

end ZetaTheory.DefectVanishesOn.GridAssembly.AuxiliaryEstimates7
