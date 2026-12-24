/- Reading edition
States and proves a lifted wide-scale approximation bound by combining the wide-scale
approximation with a sheared orthogonality estimate.
-/

module
public import P.Zeta.W.WideScaleApproximationStatement
public import P.Zeta.S.ShearedOrthogonalityInputs
public import P.Zeta.C.ChartFiberAverageEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

def liftedWideApproxClaim : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z : ℝ} {R₀ : ℕ} {Θ radius3 US zc : ℝ} {ε : ℝ},
    ParameterSet h η β r k₀ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ s : DefectVanishesOn.BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    TransferCertificate.ApproxRegime scaleR S₁ deltaR → Real.log q ≤ z → radius3 ≤ Real.log q → 1 ≤ z →
    scaledHeight2 h * shiftedLevelCount β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) + C * Real.sqrt (segmentDegree β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * shiftedLevelCount β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (segmentDegree β r + 1) ≤ S₁ → shiftedLevelCount β r * (segmentDegree β r + 1) ^ 2 * D ≤ scaleR / 10 ^ 10 →
    ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc δ δ₁ o e Λ →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.VanishingWeights sc q ((stepFamily α).toBoundedStep h η),
      ControlledApprox s.y (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : GridParameters Φ β r, w.VanishingWeights sc q' ((liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η),
        ControlledApprox (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (StructuralData.stack fun x => (J' x).toRationalApproximantFamily.toStructuralData)
          ((C * ε + C * PrimePowerApproximation.lowDigitSum sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (segmentDegree β r + 1) * o + C * deltaR) * Real.sqrt (Fintype.card (GridParameters Φ β r)) + C * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR) + 1 / (scaledHeight2 h * shiftedLevelCount β r) + PrimePowerApproximation.lowDigitSum sc 7))

set_option maxHeartbeats 800000 in
theorem lifted_wide_approx : liftedWideApproxClaim := by
  obtain ⟨c₁, C₁, hI⟩ := wide_scale_approx
  obtain ⟨C₂, hC₂, hL⟩ := LogEstimates2.exists_filtered_coordinate_bound
  refine ⟨max c₁ 2000, 4 * C₂ + max C₁ 0 + 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ stepFamily k₀ D R o ν lo U δ δ₁ S Λ e scaleR S₁ deltaR z R₀ Θ radius3 US zc ε
    hN hT s hq hqAux11 hRadiusLe7 hz hRadiusLe3 hOneLeZ5 hR₀ hScaleBound35 hS₁ hD envData hYPowMulLe J hε J'
  set C : ℝ := 4 * C₂ + max C₁ 0 + 10 with hC
  have hCOneLeC : C₁ ≤ C := by have := le_max_left C₁ 0; linarith
  have hCTwoLeC : C₂ ≤ C := by have := le_max_right C₁ 0; linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hEnv := envData.env
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hEnv.threshold_le_half
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by unfold shiftedLevelCount; push_cast; ring
  have hOneLeRho : (1 : ℝ) ≤ shiftedLevelCount β r := by rw [hρ]; have := (Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _); linarith
  have ht : (0 : ℝ) < scaledHeight2 h * shiftedLevelCount β r := mul_pos (by unfold scaledHeight2; linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) with htDef
  have hTCoeEq : (t : ℝ) = scaledHeight2 h * shiftedLevelCount β r := Real.coe_toNNReal _ ht.le
  have hTPos : 0 < t := Real.toNNReal_pos.mpr ht
  have hPoint : admissiblePoint threePoints (0, 1) := ⟨by simp, fun v => by fin_cases v <;> norm_num [threePoints]⟩
  obtain ⟨X₀, -, -, hXZero, -⟩ := exists_disjoint_uniform_copy (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have hEpsSqrtCardProdNonneg : 0 ≤ ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := le_trans dist_nonneg (hε X₀ hXZero)
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := s.rat X₀ hXZero
    exact le_trans dist_nonneg hu
  have hδr : 0 ≤ deltaR := le_trans (by have := hRadiusLe7.hBase3; positivity) hRadiusLe7.lo_le2
  have hW : (Fintype.card (GridParameters Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * (segmentDegree β r + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (segmentDegree β r + 1)), Fintype.card_fin]; push_cast; ring
  have hSqrtCardEq : Real.sqrt (Fintype.card (GridParameters Φ β r)) =
      Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt (segmentDegree β r + 1) := by
    rw [hW, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hEpsSqrtCardNonneg : 0 ≤ ε * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [hSqrtCardEq, ← mul_assoc]; exact mul_nonneg hEpsSqrtCardProdNonneg (Real.sqrt_nonneg _)
  have hwt : ∀ l : Fin (segmentDegree β r + 1), (levelFraction β r l : ℝ) ≤ 1 := by
    intro l
    have : levelFraction β r l ≤ 1 := by
      unfold levelFraction
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show segmentDegree β r - (l : ℕ) + r ≤ shiftedLevelCount β r by unfold shiftedLevelCount; omega)
    exact_mod_cast this
  have hSqrtSumSqLe : Real.sqrt (∑ l : Fin (segmentDegree β r + 1),
      ((levelFraction β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2) ≤
      ε * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨hEpsSqrtCardNonneg, ?_⟩
    calc ∑ l : Fin (segmentDegree β r + 1), ((levelFraction β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2
        ≤ ∑ _l : Fin (segmentDegree β r + 1), (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (NNReal.coe_nonneg _) (hwt l))
      _ = (ε * Real.sqrt (Fintype.card (GridParameters Φ β r))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hW]
          push_cast; ring
  have hw : ControlledApprox (stackScaledComap (β := β) s.y) (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))
      (ε * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
    have h0 : ControlledApprox (stackScaledComap (β := β) s.y) (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)) _ :=
      ControlledApprox.comap2 _ (ControlledApprox.stack fun l : Fin (segmentDegree β r + 1) => ControlledApprox.smul (levelFraction β r l) hε)
    intro X hX
    exact (h0 X hX).trans hSqrtSumSqLe
  have hRhoNeZero : (shiftedLevelCount β r : ℝ) ≠ 0 := by linarith
  have hApproxAtPoints : ∀ i : Fin 3, ControlledApprox (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) s.y))
      (coordinateSetoid (β := β) (some (threePoints i)) q' (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
      (ε * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
    intro i
    have h3 := ControlledApprox.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
      (GradedFlag.controlledApprox_pushed (q' := fun _ : GridParameters Φ β r => q') (some (threePoints i)) (2 * r : ℝ≥0)
        (ControlledApprox.smul (shiftedLevelCount β r : ℝ≥0) hw))
    intro X hX
    refine (h3 X hX).trans (le_of_eq ?_)
    push_cast
    exact inv_mul_cancel_left₀ hRhoNeZero _
  set R₀' : ℕ := max R₀ (⌈scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2⌉₊ + 2) with hPowerBound6
  have hRZeroLeMax : R₀ ≤ R₀' := le_max_left _ _
  have hHundredLeHT : 100 ≤ h * sc.T := by nlinarith
  have hHTSqLeG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by have := le_max_right c₁ 2000; omega)) hEnv.scaleCondition
  have hHundredHTLeG : 100 * (h * sc.T) ≤ sc.G :=
    calc 100 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
          mul_le_mul_of_nonneg_right hHundredLeHT (by linarith)
      _ = (h * sc.T) ^ 2 := by ring
      _ ≤ sc.G := hHTSqLeG
  have hOneLeG : 1 ≤ sc.G := by linarith
  have hRLeWeight : (r : ℝ) ≤ segmentDegree β r := by
    unfold segmentDegree
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hN.betaPos]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have := mul_le_mul_of_nonneg_left hN.beta_le_one_twentieth hr0
    linarith
  have hOneLeTheta : 1 ≤ Θ := le_trans (by linarith) envData.hSizeLeTheta
  have hThetaLeT : Θ ≤ sc.T :=
    le_trans (le_self_pow₀ hOneLeTheta (by have := le_max_right c₁ 2000; omega)) hEnv.powerBound2
  have hThetaPowLeT3 : Θ ^ (2000 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hOneLeTheta (le_max_right c₁ 2000)) hEnv.powerBound2
  have hThetaLeTPow : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ Θ := by linarith
    have e : (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hThetaPowLeT3 (by positivity)
  have hLogQLe5 : 2 * Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := envData.hULower8
    have h2 := envData.hUAddLogLeUS
    have h3 := envData.hUSLe
    have h4 := envData.valLeOne
    have h5 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
    linarith
  have hScaleRhoLeFiveHT : scaledHeight2 h * shiftedLevelCount β r ≤ 5 * (h * sc.T) := by
    rw [hρ]; unfold scaledHeight2
    have hx : (segmentDegree β r : ℝ) + 2 * r ≤ 3 * sc.T := by linarith [envData.hSizeLeTheta]
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ h)
    linarith
  have hR1 : scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [hPowerBound6, Nat.cast_max]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Nat.le_ceil (scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2)]
  have hMaxRLeGPowFour : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [hPowerBound6, Nat.cast_max]
    have hGLePowFour : sc.G ≤ sc.G ^ 4 := le_self_pow₀ hOneLeG (by norm_num)
    refine max_le (by linarith) ?_
    push_cast
    have hx0 : 0 ≤ scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 := by positivity
    have := Nat.ceil_lt_add_one hx0
    have ha : scaledHeight2 h * shiftedLevelCount β r ≤ sc.G := by linarith
    have hx1 : scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have hGLeCube : sc.G ≤ sc.G ^ 3 := le_self_pow₀ hOneLeG (by norm_num)
    have hGCubeBound : 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hGMulSqEqCube : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have hGMulCubeEqPowFour : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  set A : ℝ := R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ with hA
  have hs1 : 0 ≤ Real.sqrt (segmentDegree β r + 1) := Real.sqrt_nonneg _
  have hWeightAddOneNonneg : (0 : ℝ) ≤ segmentDegree β r + 1 := by positivity
  have hProductLeSOne : C₂ * shiftedLevelCount β r * A * (segmentDegree β r + 1) ≤ S₁ := by
    have hS1 := hRadiusLe7.hBase3
    rcases le_or_gt 0 A with hANonneg3 | hANonneg3
    · have hCLower5 : 0 ≤ C := by linarith [le_max_right C₁ 0]
      have h2 : 0 ≤ shiftedLevelCount β r * A * (segmentDegree β r + 1) := by
        have : (0 : ℝ) ≤ shiftedLevelCount  β r := by linarith
        exact mul_nonneg (mul_nonneg this hANonneg3) hWeightAddOneNonneg
      have := mul_le_mul_of_nonneg_right hCTwoLeC h2
      linarith
    · have hRhoPos2 : (0 : ℝ) < shiftedLevelCount β r := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_neg_of_pos_of_neg (mul_pos hC₂       hRhoPos2) hANonneg3).le hWeightAddOneNonneg
      linarith
  have hProductLeRDivT : C₂ * A * (segmentDegree β r + 1) ≤ (R₀ : ℝ) / (t : ℝ) := by
    rw [hTCoeEq, le_div_iff₀ ht]
    have hB : 0 ≤ C * Real.sqrt (segmentDegree β r + 1) * (o + 1) := by
      have : 0 ≤ C := by linarith
      positivity
    rcases le_or_gt 0 A with hANonneg3 | hANonneg3
    · have h2 : 0 ≤ A * (segmentDegree β r + 1) := mul_nonneg hANonneg3 hWeightAddOneNonneg
      have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCTwoLeC h2) ht.le
      have k2 := mul_nonneg ht.le hB
      linarith
    · have k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_neg_of_pos_of_neg hC₂ hANonneg3).le hWeightAddOneNonneg) ht.le
      have : 0 ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      linarith
  have hLAtIndex := fun i => hL (q' := q') hN s.rat ho hRadiusLe7 hz hOneLeZ5 hProductLeSOne hD hProductLeRDivT i
  have hc1 : ControlledApprox (threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)) (threePointCombination h q' R₀' (stackScaledComap (β := β) s.y))
      (4 * (C₂ * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR))) + 4 / t) :=
    averaged_close_of_radius_le threePoints_injective hPoint (by norm_num) hTPos hRZeroLeMax _ hLAtIndex
  have hControlledApprox : ControlledApprox (threePointCombination h q' R₀' (stackScaledComap (β := β) s.y))
      (threePointCombination h q' R₀' (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
      (ε * Real.sqrt (Fintype.card (GridParameters Φ β r)) + 2 / t) :=
    ControlledApprox.averagedStructuralData threePoints_injective hPoint (by norm_num) hTPos R₀' hApproxAtPoints
  have hBalanceInit : ScaleConditions2 c₁ Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 :=
    { envData with
      env := WeightedStepFiberCompatibility.ScaleBounds7.mono (le_max_left c₁ 2000) envData.env
      firstNonneg := le_rfl
      deltaNonneg := le_rfl
      oNonneg := le_rfl
      eNonneg2 := le_rfl
      lambdaNonneg := le_rfl }
  have hTPowLeQ2 : sc.T ^ C₁ ≤ (q' : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le hOneLeT hCOneLeC) hqAux11
  have hUS : Real.log q ≤ US := by
    have h1 := envData.hULower8
    have h2 := envData.hUAddLogLeUS
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    have h4 : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
    linarith only [hz, h1, h2, h3, h4]
  have hc3 := hI (Q := q) (Q' := q') (R₀ := R₀') hN hBalanceInit s.scaleBound2 s.depthBound s.componentBound s.joinBound hq hTPowLeQ2
    hRadiusLe3 hUS hYPowMulLe hLogQLe5 hR1 hMaxRLeGPowFour J J'
  intro X hX
  have d1 := hc1 X hX
  have d2 := hControlledApprox X hX
  have d3 := hc3 X hX
  clear hc1 hControlledApprox hc3 hLAtIndex hApproxAtPoints hw hε hI hL hBalanceInit
  have hCLower5 : 0 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 7 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hSqrtCardNonneg : 0 ≤ Real.sqrt (Fintype.card (GridParameters Φ β r)) := Real.sqrt_nonneg _
  have hEtaSqrtRThetaNonneg : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.etaPos.le (Real.sqrt_nonneg _)
  have hinv : 0 < 1 / (scaledHeight2 h * shiftedLevelCount β r) := one_div_pos.mpr ht
  have dt := dist_triangle4 ((threePointCombination h q' R₀ (stackScaledComap (β := β) s.y)).Y X)
    ((threePointCombination h q' R₀' (stackScaledComap (β := β) s.y)).Y X)
    ((threePointCombination h q' R₀' (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))).Y X)
    ((StructuralData.stack fun x => (J' x).toRationalApproximantFamily.toStructuralData).Y X)
  rw [hTCoeEq] at d1 d2
  have hFourCTwoMulLe : 4 * (C₂ * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR))) ≤ C * (Real.sqrt (segmentDegree β r + 1) * (o + deltaR)) := by
    have hX : 0 ≤ Real.sqrt (segmentDegree β r + 1) * (o + deltaR) := by positivity
    have h4 : 4 * C₂ ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h4 hX
    linarith only [this]
  have k2 : C₁ * (1 / (scaledHeight2 h * shiftedLevelCount β r)) + 6 * (1 / (scaledHeight2 h * shiftedLevelCount β r)) ≤ C * (1 / (scaledHeight2 h * shiftedLevelCount β r)) := by
    have hCOneAddSixLeC : C₁ + 6 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right hCOneAddSixLeC hinv.le
    linarith only [this]
  have hFourDivEqMul : 4 / (scaledHeight2 h * shiftedLevelCount β r) = 4 * (1 / (scaledHeight2 h * shiftedLevelCount β r)) := by ring
  have hTwoDivEqMul : 2 / (scaledHeight2 h * shiftedLevelCount β r) = 2 * (1 / (scaledHeight2 h * shiftedLevelCount β r)) := by ring
  have hCOneDivEqMul : C₁ / (scaledHeight2 h * shiftedLevelCount β r) = C₁ * (1 / (scaledHeight2 h * shiftedLevelCount β r)) := by ring
  have hEpsSqrtCardLe : ε * Real.sqrt (Fintype.card (GridParameters Φ β r)) ≤ C * ε * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    rw [mul_assoc]
    have hOneLeC : 1 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right hOneLeC hEpsSqrtCardNonneg
    linarith only [this]
  have hDigitSumMulLe : C₁ * PrimePowerApproximation.lowDigitSum sc 7 ≤ C * PrimePowerApproximation.lowDigitSum sc 7 := mul_le_mul_of_nonneg_right hCOneLeC hLowDigitSumNonneg
  have hEtaSqrtMulLe : C₁ * η * Real.sqrt (r * Θ) ≤ C * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hCOneLeC hEtaSqrtRThetaNonneg
  have hErrorMulSqrtCardNonneg : 0 ≤ (C * Real.sqrt (segmentDegree β r + 1) * o + C * deltaR) * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    positivity
  have hCombinedErrorLe : (C₁ * PrimePowerApproximation.lowDigitSum sc 7 + C₁ * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)) ≤
      (C * PrimePowerApproximation.lowDigitSum sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (GridParameters Φ β r)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hDigitSumMulLe, hEtaSqrtMulLe]) hSqrtCardNonneg
  calc dist _ _ ≤ _ := dt
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ ≤ _ := by linarith only [hFourCTwoMulLe, k2, hEpsSqrtCardLe, hDigitSumMulLe, hEtaSqrtMulLe, hErrorMulSqrtCardNonneg, hCombinedErrorLe, hFourDivEqMul, hTwoDivEqMul, hCOneDivEqMul, hLowDigitSumNonneg, hinv, hCLower5, hSqrtCardNonneg, hEpsSqrtCardNonneg, hEtaSqrtRThetaNonneg, hCOneLeC]

end ZetaTheory.SieveParams
