/- Reading edition
Under the standard approximation hypotheses, shows that for nodes with first row
proportional, specifically three distinguished node values, the comparison relation holds
between lifted families and band data.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.W.WeightedStackShiftComparison
public import P.Zeta.S.StackedFamilyAsymptoticMonotone
public import P.Zeta.T.ThetaPowerErrorAbsorptionPart2
public import P.Zeta.P.PushedComparisonTransfer
public import P.Zeta.A.ActionComparisonCalculus


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BranchSpaceBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.ProjectiveLineShells

open Classical

set_option maxHeartbeats 800000 in
theorem branchSpace_le_of_first_row_proportional (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ,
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
      Le (liftAdd (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (descendingWeightedStack r (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData)))) (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y)))
        ((C * r * δ + C * r ^ 2 * o) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 3 + Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 10) := by
  refine ⟨0, fun ce _ => ⟨12, fun C hC A => ?_⟩⟩
  obtain ⟨c₁, hc₁⟩ := ThetaPowerErrorAbsorption.error_terms_le_theta_pow_sqrt A
  refine ⟨max c₁ 1000, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hEta hEtaLe hQScale hLogQBound hq'
    hEncodedGe hEncodedLe2 hε0 hkAux4 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hDeltaLower3 hUnitNondegenerate hScaledSum4 hT S Q₀ Q₁ _ _ hQZeroSize2 hQ₁ hQRange2 hlo hHi hLogQBound6 J R' hOneLeScale4
    hRBound8 v hWitness
  have hΘ : 100 ≤ Θ := hEnergy.ge
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hEnergy.pow_le
  have hCardProdLe : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hEnergy.names
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith
  have hThousandLeC : (1000 : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right c₁ 1000) hc
  have hThetaLeRootT : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at hThousandLeC
      norm_num at hThousandLeC
    have h1 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
      calc Θ = (Θ ^ c) ^ ((c : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ sc.T ^ ((c : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (by linarith) _) hThetaPowLeT (by positivity)
    refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le hOneLeT ?_)
    rw [one_div]
    exact inv_anti₀ (by norm_num) hThousandLeC
  have hRootTNonneg : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTNonneg _
  have hRootTLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hcard : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hCardSigmaPos : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_left (r + 1) hCardSigmaPos
  have hCardSigmaLeProd : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have hCardProdLeRootT : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans hCardProdLe hThetaLeRootT
  have hCardLeProdCard : (Fintype.card σ₀ : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast hCardSigmaLeProd
  have hCardGe : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast hrM
  have hCardSigmaLeRootT : (Fintype.card σ₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans hCardLeProdCard hCardProdLeRootT
  have hLogQOneLeRootT : Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQOneNonneg : 0 ≤ Real.log Q₁ := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q₁)
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have h1 := S.abv (fun _ => Q₁) (fun _ => hQ₁) (fun _ => ⟨hlo, hHi⟩) J
  have h2 := WeightedStackComparison.weightedStack_shift_le r hDeltaLower3 h1
  have hS' : (Fintype.card σ₀ : ℝ) * Real.log Q₁ ≤ Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCardLeProdCard hLogQOneNonneg) (mul_le_mul_of_nonneg_left hLogQOneLeRootT hCardNonneg)
  have hJBound := MonotoneStack.asympMonotone_of_weight_stack hT r hCardSigmaLeRootT hLogQOneLeRootT J hS'
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases hWitness with h' | h' | h'
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
  have hVWeightLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [nodeWeight]
    | some u =>
      show ((nodeWeight (some u) : ℝ≥0) : ℝ) ≤ 4
      simp only [nodeWeight]
      norm_num
  have hρ : (r : ℝ) + ((0 : ℝ≥0) : ℝ) ≤ sc.T := by
    rw [NNReal.coe_zero, add_zero]
    linarith
  have hLogProdQOneBound : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hLogQOneLeRootT hCardNonneg
  have hPowFourLeTen : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hQPrimeNonneg : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hQ' : ∀ _α : σ₀ × Fin (r + 1), (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := fun _ =>
    le_trans (mul_le_mul_of_nonneg_left hPowFourLeTen hQPrimeNonneg) hQZeroSize2
  have hq3 : ∀ _α _β : σ₀ × Fin (r + 1), 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    intro _ _
    have hk : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * q' := by positivity
    have := mul_le_mul_of_nonneg_left hPowFourLeTen hk
    calc 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ 3 ^ r * ((r : ℝ) + 1) * q' * sc.T ^ 10 := this
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hQScale
  have hLogProdSumBound : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₀ : ℝ)) + Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Finset.prod_const, Finset.card_univ, Real.log_pow,
      ← mul_add]
    have hCardMulLogSumBound : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * (Real.log Q₀ + Real.log Q₁) ≤
        sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
      have hx : Real.log Q₀ + Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hx hCardNonneg) (mul_le_mul_of_nonneg_right hCardProdLeRootT hRootTNonneg)
    refine le_trans hCardMulLogSumBound ?_
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have h3 := GradedFlag.pushed_le_of_le (Φ := σ₀) (r := r) (Q := fun _ => Q₁) (q := fun _ => q) (Q' := fun _ => Q₀)
    (q' := fun _ => q') hT v hv' 0 hρ _ _ h2 hJBound hLogProdQOneBound hQ' hq3 hLogProdSumBound hCardProdLeRootT
  have h4 := le_smul h3 (nodeWeight v)
  refine le_mono_error2 h4 ?_
  have hX : 0 ≤ (r : ℝ) * δ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hDeltaLower3) (Real.sqrt_nonneg _)
  have he1 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := Real.rpow_nonneg hTNonneg _
  have hLowDigitSumFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTNonneg _
  have hκ : 0 ≤ hKBound6 (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) :=
    Real.sqrt_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hDigitSumExprNonneg : 0 ≤ ((r : ℝ) + 1) * r * (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card σ₀)) +
      8 * ((r : ℝ) + 1) * r * hKBound6 (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) +
      PrimePowerApproximation.lowDigitSum sc 5 := by
    have ha : 0 ≤ ((r : ℝ) + 1) * r := mul_nonneg (by linarith) hr0
    exact add_nonneg (add_nonneg (mul_nonneg ha (mul_nonneg he1 (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hr0) hκ)) hLowDigitSumFiveNonneg
  have hCOneApplied := hc₁ c (le_trans (le_max_left c₁ 1000) hc) Θ sc (Fintype.card (σ₀ × Fin (r + 1))) r
    (Fintype.card σ₀) hT hΘ hThetaPowLeT hCardProdLe hrM hCardSigmaLeProd
  have hMulWeight := mul_le_mul_of_nonneg_right hVWeightLeFour (add_nonneg hX hDigitSumExprNonneg)
  have hCX := mul_nonneg (sub_nonneg.mpr hC) hX
  have hY : 0 ≤ C * r ^ 2 * o * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hr0 2)) hONonneg) (Real.sqrt_nonneg _)
  linarith [hMulWeight, hCX, hY, hCOneApplied]

end ZetaTheory.DefectVanishesOn.BranchSpaceBounds
