/- Reading edition
Given the band approximant hypothesis and a positive cut-out exponent, produces constants
and an approximant for grid profile families with radius, error and valuation bounds in
the scale and that exponent.
-/

module

public import P.Zeta.C.CombinedShiftedGridProfiles
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.S.StageSetupAndItsConsequences
public import P.Zeta.S.StageWeightSystemAvailability
public import P.Zeta.W.WeightTransferAcrossSumIndexing
public import P.Zeta.L.LevelIndicatorProfileIsAdmissible
public import P.Zeta.G.GridProductExpansionTransfer
public import P.Zeta.P.ParameterInequalitiesForLevelReduction
public import P.Zeta.S.SplitIndexTranslationTransfer
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.PathApproximationStability
import P.ZeroEstimates.P.PlaceNuDistanceEqualsCenteredDistance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

theorem exists_grid_transfer_for_exponent (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ kappa45 : ℝ, 0 < kappa45 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → sc.n = n → BandScaleBounds c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → UnitIntervalModel η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ kappa45 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : HasLocalProductExpansion w sc h η (fun α => WeightSystem.indicatorBelow (g α)) (fun _ => 2 ^ side) D (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + PrimePowerApproximation.lowDigitSum sc 5),
    PrimePowerApproximation.UniformStackApproximation sc (fun α => (WeightSystem.indicatorBelow (g α)).toBoundedStep h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (2 * δ + PrimePowerApproximation.lowDigitSum sc 5) →
    Nonempty (BandExpansionData w sc h η (σ₁ × Fin N) (fun α => g (Sum.inl α.1)) (2 ^ side)
      (N * D - N * h * (∑ i : σ₀, WeightSystem.wt (WeightSystem.indicatorBelow (g (Sum.inr i))) η m 0 (topScaleIndex η)) * (side * Real.log 2) +
        C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + PrimePowerApproximation.lowDigitSum sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c₀ * Real.log sc.T) (C * δ + PrimePowerApproximation.lowDigitSum sc 9)) := by
  obtain ⟨c₀, hBaseConst⟩ := SieveParams.frame_band_approximation_transfer hH
  obtain ⟨ceRight, hSize⟩ := StageAssembly.stage_setup_consequences c₀
  obtain ⟨jBase, hJ⟩ := StageAssembly.stage_weight_systems_exist hH c₀
  obtain ⟨cCop, hCBound⟩ := AuxiliaryEstimates7.transfer_product_expansion hH
  obtain ⟨numParam, hWeightBound⟩ := AuxiliaryEstimates7.exists_uniform_band_parameter_bounds c₀
  refine ⟨ceRight + jBase + cCop + numParam, fun kappa45 hKc => ?_⟩
  obtain ⟨C, hC, hForCe⟩ := hWeightBound kappa45 hKc
  refine ⟨C, hC, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := hSize ce (by omega)
  obtain ⟨c₂, hJAtCe⟩ := hJ ce (by omega)
  obtain ⟨c₃, hCopAtCe⟩ := hCBound ce (by omega)
  obtain ⟨c₄, hN⟩ := hForCe ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + 20, fun c hc => ?_⟩
  intro Θ B x w sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hS hn hEnergy hEnergyAux hm hMAux hg hK hN1 hN2 hz hq hη
    hD hNDLeHalfHT hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix s hApproximation2
  haveI : Nonempty (σ₁ ⊕ σ₀) := ⟨Sum.inl (Classical.arbitrary σ₁)⟩
  have hh : 0 < h := lt_of_lt_of_le (by have := sc.hundred_le_T; positivity) hS.hPowLeH
  have hEtaPos : 0 < η := hEnergy.hEtaPos7
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := hEnergy.scaleEta_pos_le_one.trans (by norm_num)
  have hβ : (GridBandApproximation.shiftedGrid hh hEtaPos hEtaLeOneDivFifty 0 (topScaleIndex η)).β = h := by simp [GridBandApproximation.shiftedGrid]
  have hP : ∀ α, (WeightSystem.indicatorBelow (g α)).withinBounds m 0 (topScaleIndex η) := fun α =>
    AuxiliaryEstimates7.within_bounds_of_height_support hEtaPos (hg α) (fun k hk => hMAux α k hk)
  have hSumTypeCondition : StageAssembly.StageSetup ce c Θ B x sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
      (fun α => WeightSystem.indicatorBelow (g α)) (fun _ => side) U :=
    ⟨hS, hn, hEnergy, inferInstance, by linarith [hEnergy.names, hEnergy.ge], hN1, hN2, by exact_mod_cast hm, hP,
      fun _ => le_rfl, fun _ => hq, hz, hη, hEnergyAux, hUnitNondegenerate⟩
  obtain ⟨hScaleOk, hMid, ⟨Ω, hGroundFamily⟩, hBalance⟩ := hR c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀)
    (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => WeightSystem.indicatorBelow (g α)) (fun _ => side) U hh hEtaPos hEtaLeOneDivFifty hSumTypeCondition
  obtain ⟨hJNonneg, hM1, hM2, hM3, hGrowth, hLogQBound, h5, hMSix, hVariation⟩ := hJAtCe c (by omega) Θ B x w sc h η n m
    (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => WeightSystem.indicatorBelow (g α)) (fun _ => side) U hSumTypeCondition
  obtain ⟨⟨hParamOne, hParamTwo, hParamThree, hParamFour, hParamFive, hParam5⟩, ⟨hRangeOne, hRayInput, hRangeThree, hRangeFour, hRangeFive, hRangeSix, hRangeSeven, hRangeEight⟩, sampleDegrees, hPeriodLeft, hPeriodRight, hMonoLeft, hSmall, hDenomNeZero, hSmallVal,
    hRatioZeroOne, hSide2, hFirstBound2, hRatioOneThreeNe⟩ := hN c (by omega) Θ B x sc h η n m σ₁ σ₀ g side N D o ε U δ hS hn hEnergy hEnergyAux hm hMAux hg
    hK hN1 hN2 hz hq hη hD hNDLeHalfHT hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix
  obtain ⟨y, hyR, hYCondition, hyA⟩ := hCopAtCe c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
    (fun α => WeightSystem.indicatorBelow (g α)) U hSumTypeCondition hD hParam5 (by positivity) le_rfl hParamOne hParamTwo hParamThree hParamFour hParamFive hParamSix s hApproximation2
  let J : ∀ α : σ₁ ⊕ σ₀, w.VanishingWeights sc (2 ^ side) ((WeightSystem.indicatorBelow (g α)).toBoundedStep h η) := fun α => (hJNonneg α).some
  let sideScale : σ₁ ⊕ σ₀ → ℕ := fun _ => 2 ^ (side + 2 * sc.n)
  have hSideProductBound : ∀ α, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α : ℕ) : ℝ) *
      ((GridBandApproximation.shiftedGrid hh hEtaPos hEtaLeOneDivFifty 0 (topScaleIndex η)).β * sc.T) ^ c₀ ≤ sideScale α := by
    intro α
    rw [hβ]
    exact hM1 α
  have hQInRange : ∀ α (Q : ℕ) [NeZero Q], sideScale α ≤ Q → Q ≤ sideScale α * (fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α →
      Nonempty (w.VanishingWeights sc Q ((WeightSystem.indicatorBelow (g α)).toBoundedStep h η)) := fun α Q _ h1 h2 => hM3 α Q h1 h2
  let q' : σ₀ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have hQPrimeLower : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have hScaledQPrimeUpper : ∀ i, (q' i : ℝ) * ((GridBandApproximation.shiftedGrid hh hEtaPos hEtaLeOneDivFifty 0 (topScaleIndex η)).β * sc.T) ^ (2 * c₀) ≤
      (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr i) : ℕ) : ℝ) := by
    intro i
    rw [hβ]
    push_cast [q']
    exact hMSix (Sum.inr i)
  let ζ' : ∀ i, CellStableFamily w sc (q' i) ((WeightSystem.indicatorBelow (g (Sum.inr i))).toBoundedStep h η) := fun i =>
    (hVariation (Sum.inr i)).choose
  have hζ' : ∀ i (X : SampleDomain → ZMod (q' i)), Uniform2 X →
      |norm2 ((ζ' i).Y X) ^ 2 - crossEnergy sc.n ((WeightSystem.indicatorBelow (g (Sum.inr i))).toBoundedStep h η)
        ((WeightSystem.indicatorBelow (g (Sum.inr i))).toBoundedStep h η)| ≤ 1 / sc.T :=
    fun i X hX => (hVariation (Sum.inr i)).choose_spec.norm_sq_eq_weighted_step_sum X hX
  have hy₀ : ∀ X : SampleDomain → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod ((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) k.1), Uniform2 X →
      w.PathApproximation (y.Y X) (Θ ^ 5 * Real.sqrt N) (N * D + h)
          (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧
        dist (y.Y X) (w.stackedOutput N J fun k ω => X ω k) ≤
          (2 * ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) :=
    fun X hX => ⟨hyR X hX, hYCondition J X hX⟩
  have hI : AdaptedPathDistanceIdentity w.A := fun ℓ x x' hx hx' => dist_nu_eq_dist_centered w.exact ℓ hx hx'
  obtain ⟨sizeCeiling, hNatCast, y', -, hnr, hYPrimeCondition, -, hkp, -⟩ := hBaseConst w hI sc (GridBandApproximation.shiftedGrid hh hEtaPos hEtaLeOneDivFifty 0 (topScaleIndex η))
    (2 * Θ) (side * Real.log 2) hMid σ₁ σ₀ N (fun α => (WeightSystem.indicatorBelow (g α)).toBoundedStep h η) (fun _ => 2 ^ side) Ω
    hGroundFamily J sideScale hSideProductBound hM2 hQInRange q' hQPrimeLower hScaledQPrimeUpper ζ' hζ' y _ _ _ (2 * ε + PrimePowerApproximation.lowDigitSum sc 5 + PrimePowerApproximation.lowDigitSum sc 6) hy₀ hRangeOne hRayInput hRangeThree
    (by rw [hβ]; exact hRangeFour) hRangeFive hRangeSix hRangeSeven hRangeEight ((h * sc.T) ^ 2) sc.T (1 / sc.T) hBalance sampleDegrees (by rw [hβ]; exact hPeriodLeft)
    (by rw [hβ]; exact hPeriodRight)
  have hTwentyLeCastSum : (20 : ℝ) ≤ ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ c₁ + c₂ + c₃ + c₄ + 20)
  have hUle : U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T ≤
      U - 20 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right hTwentyLeCastSum hRatioOneThreeNe
    linarith
  have hApprox18 : PrimePowerApproximation.UniformStackApproximation sc (fun α : σ₁ × Fin N => (WeightSystem.indicatorBelow (g (Sum.inl α.1))).toBoundedStep h η) y'
      (3 * sc.n * Real.log sc.Y) (U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T)
      (C * δ + PrimePowerApproximation.lowDigitSum sc 9) := by
    intro Q _ hQ hQl J'
    have hRightSideTPowBound : ∀ j : σ₀, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr j) : ℕ) : ℝ) * sc.T ^ 10 ≤
        (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) := fun j => (hGrowth (Sum.inr j)).1
    have hLogQZeroRange : ∀ j : σ₀, 3 * sc.n * Real.log sc.Y ≤ Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ∧
        Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T :=
      fun j => ⟨(hGrowth (Sum.inr j)).2.1, hSide2⟩
    let J₀ : ∀ j : σ₀, w.VanishingWeights sc ((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j)
        ((WeightSystem.indicatorBelow (g (Sum.inr j))).toBoundedStep h η) := fun j =>
      (hM3 (Sum.inr j) (2 ^ (side + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some
    have hLogQRange : ∀ k, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U - 20 * Real.log sc.T :=
      fun k => ⟨(hQl k).1, (hQl k).2.trans hUle⟩
    have hk := StageAssembly.le_stack_of_dominates_valuation (q := fun _ : σ₁ ⊕ σ₀ => 2 ^ side)
      (p := fun α => (WeightSystem.indicatorBelow (g α)).toBoundedStep h η) y hyA hRightSideTPowBound hLogQZeroRange J₀ hQ hLogQRange J'
    exact le_mono_error2 (hkp _ _ hk) hRatioZeroOne
  let boundedFam : ∀ k : σ₁ × Fin N, CellStableFamily w sc (2 ^ side) ((WeightSystem.indicatorBelow (g (Sum.inl k.1))).toBoundedStep h η) := fun k =>
    (PrimePowerApproximation.exists_regular_of_approximant hScaleOk (hLogQBound (Sum.inl k.1)) (J (Sum.inl k.1))).choose
  have hProjectionAndApprox : ∀ k, (boundedFam k).toStructuralData = (J (Sum.inl k.1)).toRationalApproximantFamily.toStructuralData ∧ PrimePowerApproximation.CellApproximationBounds (boundedFam k) := fun k =>
    (PrimePowerApproximation.exists_regular_of_approximant hScaleOk (hLogQBound (Sum.inl k.1)) (J (Sum.inl k.1))).choose_spec
  have hpi : (StructuralData.stack fun k : σ₁ × Fin N => (boundedFam k).toStructuralData) =
      StructuralData.stack fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toRationalApproximantFamily.toStructuralData := by
    congr 1
    funext k
    exact (hProjectionAndApprox k).1
  refine ⟨⟨⟨boundedFam, fun k => (hProjectionAndApprox k).2, y', pathApprox_mono hYPrimeCondition hSmall (by rw [hβ]; exact hMonoLeft) hDenomNeZero, ?_⟩, hApprox18⟩⟩
  intro X hX
  rw [hpi]
  exact (hnr X hX).trans hSmallVal

end ZetaTheory.DefectVanishesOn.GridAssembly
