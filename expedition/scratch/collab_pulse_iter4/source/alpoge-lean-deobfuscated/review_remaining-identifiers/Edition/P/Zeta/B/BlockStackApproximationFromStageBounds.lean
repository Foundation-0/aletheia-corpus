/- Reading edition
Combines band and Gram approximation hypotheses with supplied stage parameters to obtain
good block approximants whose stack approximates the given graded family.
-/

module
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.G.GridProfileApproximantAssembly
public import P.Zeta.B.BlockApproximationParameterSelection
public import P.Zeta.G.GroupedProfileApproximationStep
public import P.Zeta.P.PairedProfileIterationBounds
public import P.Zeta.R.RepeatedStepFamilyApproximation
public import P.Zeta.S.StepFamilyParameterMonotonicity
public import P.Zeta.B.BoundedProfileEnergyAndNorm
public import P.Zeta.P.ProfileDataReindexing
public import P.Zeta.C.ConcentratedProfileSupportBounds
public import P.Zeta.W.WeightSplittingAndTaperedBlocks
public import P.Zeta.U.UnitIntervalProfileExpansionStep
public import P.Zeta.B.BlockDataMonotonicityAndSizeBounds
public import P.Zeta.G.GridWeightAndStageDegreeBounds
public import P.Zeta.S.ScaleParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn.StageDegreeEstimates2

open Classical

set_option maxHeartbeats 800000 in
theorem block_stack_approx_of_stage_bounds (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce →
    ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∃ c : ℕ,
    ∀ (c' : ℕ) (fixedBound A₁ β B x η : ℝ) (n m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ) (indexType2 upperScale xThird xFinal : ℝ) (w : Setup2) (sc : InfiniteDepthScaling)
      (h E ρ o ε U δ : ℝ),
    c ≤ c' → ProfileFamilyConstruction.ProfileScaleHypotheses ce c' B x sc h → sc.n = n → 0 < β → β ≤ 1 / 500 → UnitIntervalModel η f → isConcentratedProfile cp m η f →
    (∀ ℓ k, f ℓ k ≤ m) → e₀ ≤ side → 0 ≤ E → 0 ≤ ε → 0 ≤ δ → 0 ≤ o →
    StageParameterBounds C fixedBound A A₁ cp c x η n m ⌊cp * m / 2⌋₊ (Fintype.card Λ) side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
      ⌊Real.log (x ^ (-A₁)) / η⌋ indexType2 upperScale xThird xFinal sc.T h sc.Y E ρ o ε U δ →
    stageDominates w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : BlockApproximationData w sc h η β ⌊cp * m / 2⌋₊ (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'')) (2 ^ eq₂) (2 ^ e₃)
        (replicatedBlockWeight f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * totalReplicatedBlockWeight η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
          fixedBound * h * Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (fixedBound * ⌊cp * m / 2⌋₊ * Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
        (3 * sc.n * Real.log sc.Y) (U / 2) (fixedBound * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''), CellStableFamily w sc (2 ^ eq₂) ((replicatedBlockWeight f α).toBoundedStep h η),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
        ControlledApprox S.y (StructuralData.stack fun α => (ζ α).toStructuralData)
          ((fixedBound * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')))) := by
  obtain ⟨ceMinK, hK⟩ := exists_unit_interval_expansion_step hH
  obtain ⟨ceMinU, hU⟩ := exists_grouped_profile_approximation hH hT
  obtain ⟨ceMinS, hS⟩ := exists_paired_profile_iteration hH
  obtain ⟨ceMinM, hM⟩ := exists_repeated_layer_stack_approx hH
  refine ⟨max (max ceMinK ceMinU) (max ceMinS ceMinM), fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK⟩ := hK ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce) cp hcp
  obtain ⟨C₂, hC₂, hU⟩ := hU ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨C₃, hOneLeCThree, hS⟩ := hS ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨C₄, hOneLeCFour, hM⟩ := hM ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _)), fun A hA => ?_⟩
  obtain ⟨c₁, hK⟩ := hK (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c₂, hU⟩ := hU (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_left _ _)) A hA
  obtain ⟨c₃, hS⟩ := hS (max (max C₁ C₂) (max C₃ C₄)) ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨c₄, hM⟩ := hM (max (max C₁ C₂) (max C₃ C₄)) ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro c' fixedBound A₁ β B x η n m Λ _ _ _ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' indexType2 upperScale xThird xFinal w sc h E ρ o ε U δ
    hc' hProdCompat hn hβ hOneLeBeta3 hAdmissible hFm hfm he₀ hE hε hδ ho hN hDirLatticeFormula
  subst hn
  have hOneLeMaxC : (1 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := le_trans hC₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hMaxCNonneg : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ C₄) := by linarith
  have hx1 : 1 ≤ x := hN.oneLeX
  have hHundredLeT : (100 : ℝ) ≤ sc.T := hN.hundred_le_T
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := hN.hPowLeH
  have hEtaPos : 0 < η := hN.hIdxGtOne.hEtaPos7
  have hEtaLeInvTenThousand : η ≤ 1 / 10000 := hN.hIdxGtOne.scaleEta_pos_le_one
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMaxCMulLogTNonneg : (0 : ℝ) ≤ (max (max c₁ c₂) (max c₃ c₄) : ℕ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
  have hScalePowNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := Real.rpow_nonneg hTNonneg _
  have hCut2 : ProfileFamilyConstruction.ProfileScaleHypotheses ce (max (max c₁ c₂) (max c₃ c₄)) B x sc h := ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx1 hc' hProdCompat
  have hr1 : 1 ≤ ⌊cp * m / 2⌋₊ := hN.hHalfLeR
  have hrm : ⌊cp * m / 2⌋₊ < m := hN.hRLtM
  have hmn : m ≤ sc.n := hN.mLeN
  have hSetupFamilySpec : HasBandSupport η m (fun α : Setup3 m ⌊cp * m / 2⌋₊ Λ => shiftedHeight2 f α) := shifted_profiles_bounded_in_band hFm hfm
  have hMLeLastAddFloor : m ≤ ((Fin.last m : Fin (m + 1)) : ℕ) + ⌊cp * m / 2⌋₊ := by simp
  haveI hNontriv : Nonempty (Setup3 m ⌊cp * m / 2⌋₊ Λ) := ⟨⟨(Classical.arbitrary Λ, Fin.last m), hMLeLastAddFloor⟩⟩
  have hN₀ : 1 ≤ N₀ := hN.hOneLeN10
  have hSetupProdNonempty : Nonempty (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) := by
    obtain ⟨k⟩ := hNontriv
    exact ⟨(k, ⟨0, hN₀⟩)⟩
  obtain ⟨S₁⟩ := hK (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_left _ _)) indexType2 B x w sc h η
    sc.n m ⌊cp * m / 2⌋₊ Λ f e₀ side N₀ κ E ρ o ε U δ hCut2 hx1 rfl
    (step_of_scale_bounds hN.hIdxGtOne rfl le_rfl (by simp [Fintype.card_prod]))
    (by have := hN.clog; have : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _; linarith)
    hN.hCpMLe hrm hmn hAdmissible hfm hN.alphaSizeBound hN.hNLeTwoTheta he₀ hN.hAdmissibleFirst hN.hAdmissibleSecond hN.hAdmissibleThird hE hN.hMainBound8 hN.hRhoLeIdx hε hN.epsBound
    ho hN.scaled_neg_pow_le_neg_pow hδ hN.hULower8 hN.hULe6 hDirLatticeFormula
  have hCardEq10 : Fintype.card ((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [Fintype.card_prod, Fintype.card_prod, card_tail_index m _ Λ hrm, Fintype.card_fin, Fintype.card_fin]
  have hSetupKappaCard : (Fintype.card ((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ := by
    rw [hCardEq10]; push_cast; ring
  have hX₁ : 0 ≤ X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε := by
    unfold X₁
    have h1 : 0 ≤ ε * (sc.n : ℝ) * ((side : ℝ) * Real.log 2) ^ 2 := by
      have := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) sc.n); positivity
    exact mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) (by nlinarith [sq_nonneg (sc.n : ℝ)])
  have hSetupKappaFamily := sum_wt_le_card_mul (fun α : (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => WeightSystem.indicatorBelow (shiftedHeight2 f α.1.1))
    (fun α j k => depthProfile_le_one _ j k) hEtaPos hEtaLeInvTenThousand m
  have hSumNonneg9 : 0 ≤ ∑ α : (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α.1.1)) η m 0 (topScaleIndex η) :=
    Finset.sum_nonneg fun α _ => wt_nonneg _ hEtaPos.le _ _ _
  have hOneLeBase : (1 : ℝ) ≤ indexType2 := by linarith [hN.hIdxGtOne.ge]
  have hOneLeNZeroMulKappa : (1 : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := le_trans (one_le_pow₀ hOneLeBase) hN.alphaSizeBound
  have hSetupKappaFamilySpec : HasBandSupport η m (fun α : (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ => shiftedHeight2 f α.1.1) := by
    unfold HasBandSupport at hSetupFamilySpec ⊢
    exact ⟨fun α k => hSetupFamilySpec.1 α.1.1 k, fun α k => hSetupFamilySpec.2 α.1.1 k⟩
  have hSideMulLogTwoNonneg : (0 : ℝ) ≤ side * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg
  obtain ⟨S₂⟩ := hU (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_left _ _)) upperScale B x w sc h η m ⌊cp * m / 2⌋₊ (Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) κ
    (fun α => shiftedHeight2 f α.1.1) (x ^ (-A₁)) side eq' e₁ _ _ _ _ _ _ (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)
    hCut2 hx1 (step_of_scale_bounds hN.hXSecondPos rfl le_rfl hCardEq10.le) hN.clog hN.hSecondScale hr1 hrm.le (by exact_mod_cast hmn)
    hSetupKappaFamilySpec hSetupProdNonempty (Real.rpow_pos_of_pos (by linarith) _) hN.hKeyLower hN.hKeyUpper hN.hKeyEq
    hN.side_eq hN.hSideFirst hN.hSideSecond hN.hSideThird hN.hEOneEq hN.hSideFifth hN.hSideLast
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hOneLeBase hMaxCNonneg) hOneLeNZeroMulKappa) hN.R₁
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hSumNonneg9) hSideMulLogTwoNonneg)
      (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hX₁))
    (by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSetupKappaFamily (by linarith : (0 : ℝ) ≤ h)) hSideMulLogTwoNonneg
      have h2 := hN.D₁
      rw [hSetupKappaCard] at h1 ⊢
      linarith)
    hX₁ le_rfl
    (by unfold errorBound6; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg hTNonneg _))
    hN.hEpsilonEstimate (add_nonneg (mul_nonneg hMaxCNonneg hε) hScalePowNonneg) hN.hDeltaEstimate2 (add_nonneg (mul_nonneg hMaxCNonneg hδ) hScalePowNonneg) hN.hSumEstimate6
    (by linarith [hN.hULe6]) S₁
  have hErrorTermNonneg : 0 ≤ errorBound6 N₀ κ sc.T o := by
    unfold errorBound6; exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) ho) (Real.rpow_nonneg hTNonneg _)
  have hκ : 0 < κ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, Nat.cast_zero] at hOneLeNZeroMulKappa; linarith
  have hSetupKappaNonempty : Nonempty ((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) := by
    obtain ⟨g⟩ := hSetupProdNonempty
    exact ⟨(g, ⟨0, hκ⟩)⟩
  have hNonnegN : (0 : ℝ) ≤ upperScale := by linarith [hN.hXSecondPos.ge]
  have hCardEq2_2 : Fintype.card (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, hCardEq10, Fintype.card_fin]
  have hSetupKappaFloorCard : (Fintype.card (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * (⌊cp * m / 2⌋₊ + 1) := by
    rw [hCardEq2_2]; push_cast; ring
  have hFloorIndexedFamily := sum_wt_le_card_mul (fun α : ((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1) => weightedBandProfile ⌊cp * m / 2⌋₊ (shiftedHeight2 f α.1.1.1) α.2)
    (fun α j k => (layer_profile_within_bounds hr1 (hSetupFamilySpec.1 α.1.1.1) (support_lt_top_scale_index hEtaPos hSetupFamilySpec α.1.1.1) α.2).2.1 j k) hEtaPos hEtaLeInvTenThousand m
  have hSumNonneg2_2 : 0 ≤ ∑ α : ((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin (⌊cp * m / 2⌋₊ + 1),
      WeightSystem.wt (weightedBandProfile ⌊cp * m / 2⌋₊ (shiftedHeight2 f α.1.1.1) α.2) η m 0 (topScaleIndex η) :=
    Finset.sum_nonneg fun α _ => wt_nonneg _ hEtaPos.le _ _ _
  have hSizeBaseNonneg : 0 ≤ sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) := by unfold sizeBase; exact mul_nonneg hMaxCNonneg (by positivity)
  have heq : (0 : ℝ) ≤ eq' * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg
  have hMaxCMulNNonneg : (0 : ℝ) ≤ (max (max C₁ C₂) (max C₃ C₄)) * sc.n := mul_nonneg hMaxCNonneg (Nat.cast_nonneg _)
  obtain ⟨S₃⟩ := hS (max (max c₁ c₂) (max c₃ c₄)) ((le_max_left _ _).trans (le_max_right _ _)) xThird B x w sc h η m ⌊cp * m / 2⌋₊ ((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ)
    (fun α => shiftedHeight2 f α.1.1) N' eq' e₁ e₁' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε))
    hCut2 hx1 (step_of_scale_bounds hN.hXThirdGtOne rfl le_rfl hCardEq2_2.le) hN.clog hN.hThirdScale hr1 (by exact_mod_cast hmn)
    (by exact_mod_cast hrm.le.trans hmn) hSetupKappaFamilySpec hSetupKappaNonempty hN.hKZeroNonpos hN.hNPrimeAux hN.hRpowLeNPrime hN.N'_le
    hN.hRFirst hN.hRSecond hN.hRThird hN.hRFourth hN.hRFifth hN.hRSixth hN.hRSeventh hN.hREighth hN.hRLast
    (Real.one_le_rpow (by linarith [hN.hXSecondPos.ge]) hMaxCNonneg) hN.R₂
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hSumNonneg2_2) heq)
      (mul_nonneg (mul_nonneg (mul_nonneg hMaxCNonneg (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hX₁ (by positivity))))
    (by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hN.D₂
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFloorIndexedFamily (by linarith : (0 : ℝ) ≤ h)) heq
      rw [hSetupKappaFloorCard] at h1 ⊢
      unfold sizeBase
      linarith)
    hSizeBaseNonneg (le_of_eq (by unfold sizeBase; ring))
    (add_nonneg (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg) (Real.rpow_nonneg hTNonneg _)) hN.hTPowEstimate
    (add_nonneg (add_nonneg (mul_nonneg hMaxCNonneg (add_nonneg (mul_nonneg hMaxCNonneg hε) hScalePowNonneg))
      (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg)) (Real.rpow_nonneg hNonnegN _)) hN.hCoordLe2 hN.hSecondPowEstimate
    (add_nonneg (add_nonneg (mul_nonneg hMaxCNonneg (add_nonneg (mul_nonneg hMaxCNonneg hδ) hScalePowNonneg))
      (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg)) (Real.rpow_nonneg hNonnegN _))
    (by linarith [hN.hHeightAux5]) (by linarith [hN.hULe6])
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg)) hScalePowNonneg)
    (div_nonneg hMaxCNonneg hTNonneg) (by norm_num) (by linarith [hN.hRatioBound6]) S₂
  have hOneLeBase4 : (1 : ℝ) ≤ xThird := by linarith [hN.hXThirdGtOne.ge]
  have hOneLeNPrimeCast : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow hOneLeBase4 (by positivity)) hN.hRpowLeNPrime
  have hNPrimePos : 0 < N' := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at hOneLeNPrimeCast; linarith
  have hNonempty4 : Nonempty (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') := by
    obtain ⟨g⟩ := hSetupKappaNonempty
    exact ⟨(g, ⟨0, hNPrimePos⟩)⟩
  have hCardEq3_2 : Fintype.card ((((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, hCardEq10, Fintype.card_fin, Fintype.card_fin]
  have hSetupNPrimeFloorCard : (Fintype.card ((((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1) := by
    rw [hCardEq3_2]; push_cast; ring
  have hNPrimeIndexedFamily := sum_wt_le_card_mul (fun α : (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1) =>
      profileExcess (weightedBandProfile ⌊cp * m / 2⌋₊ (shiftedHeight2 f α.1.1.1.1) α.2) (1 / 2))
    (fun α j k => le_trans tsub_le_self
      ((layer_profile_within_bounds hr1 (hSetupFamilySpec.1 α.1.1.1.1) (support_lt_top_scale_index hEtaPos hSetupFamilySpec α.1.1.1.1) α.2).2.1 j k)) hEtaPos hEtaLeInvTenThousand m
  have hSumNonneg3_2 : 0 ≤ ∑ α : (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
      WeightSystem.wt (profileExcess (weightedBandProfile ⌊cp * m / 2⌋₊ (shiftedHeight2 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (topScaleIndex η) :=
    Finset.sum_nonneg fun α _ => wt_nonneg _ hEtaPos.le _ _ _
  have hNestedSizeBaseNonneg : 0 ≤ sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    unfold sizeBase at hSizeBaseNonneg ⊢; exact mul_nonneg hMaxCNonneg (add_nonneg hSizeBaseNonneg (by positivity))
  have hEqTwoMulLogTwoNonneg : (0 : ℝ) ≤ eq₂ * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg
  have hWeighted5 : HasBandSupport η m (fun α : (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') => shiftedHeight2 f α.1.1.1) := by
    unfold HasBandSupport at hSetupFamilySpec ⊢
    exact ⟨fun α k => hSetupFamilySpec.1 α.1.1.1 k, fun α k => hSetupFamilySpec.2 α.1.1.1 k⟩
  have hMulIndexedSum : h * (∑ α : (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1),
        WeightSystem.wt (profileExcess (weightedBandProfile ⌊cp * m / 2⌋₊ (shiftedHeight2 f α.1.1.1.1) α.2) (1 / 2)) η m 0 (topScaleIndex η)) * (eq₂ * Real.log 2) +
      (max (max C₁ C₂) (max C₃ C₄)) * h * Fintype.card ((((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin (⌊cp * m / 2⌋₊ + 1)) * (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) ≤
      h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * m * (eq₂ * Real.log 2) +
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNPrimeIndexedFamily (by linarith : (0 : ℝ) ≤ h)) hEqTwoMulLogTwoNonneg
    rw [hSetupNPrimeFloorCard] at h1 ⊢
    have h2 : (max (max C₁ C₂) (max C₃ C₄)) * h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) *
        (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε) + sc.n ^ 2) =
        h * (Fintype.card Λ * (⌊cp * m / 2⌋₊ + 1) * N₀ * κ * N' * (⌊cp * m / 2⌋₊ + 1)) * sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)) := by
      conv_rhs => rw [sizeBase]
      ring
    linarith
  obtain ⟨S₄, ζ, hζ, hMResult⟩ := hM (max (max c₁ c₂) (max c₃ c₄)) ((le_max_right _ _).trans (le_max_right _ _)) xFinal B x w sc h η β m ⌊cp * m / 2⌋₊
    (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') (fun α => shiftedHeight2 f α.1.1.1) N'' eq₂ e₃ _ _ _ _ _ _ _ _ _ _ _ (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (sizeBase (max (max C₁ C₂) (max C₃ C₄)) sc.n (X₁ (max (max C₁ C₂) (max C₃ C₄)) sc.n m ⌊cp * m / 2⌋₊ side E ε)))
    hCut2 hx1 (step_of_scale_bounds hN.hXFirstPos rfl le_rfl hCardEq3_2.le) hN.clog hβ hOneLeBeta3 hr1 hrm.le (by exact_mod_cast hmn)
    hWeighted5 (fun α k hk => shifted_profile_ge_half_floor hcp hEtaPos hEtaLeInvTenThousand hβ hOneLeBeta3 hFm α.1.1.1 k hk) hNonempty4 hN.hKZeroNonpos hN.hShiftBound2
    hN.hShiftFirst hN.hShiftSecond hN.hShiftLast
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hOneLeBase4 hMaxCNonneg) hOneLeNPrimeCast) hN.R₃
    (add_nonneg (mul_nonneg (mul_nonneg (by linarith) hSumNonneg3_2) hEqTwoMulLogTwoNonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg hMaxCNonneg (by linarith)) (Nat.cast_nonneg _)) (add_nonneg hSizeBaseNonneg (by positivity))))
    (le_trans hMulIndexedSum hN.D₃) hNestedSizeBaseNonneg (le_of_eq (by unfold sizeBase; ring))
    hN.hPairFirst hN.hPairSecond
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hMulIndexedSum]) (by norm_num))
      (Nat.cast_nonneg _)) hN.hCastEstimate)
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg) (Real.rpow_nonneg hTNonneg _)) (mul_nonneg (by norm_num) (Real.rpow_nonneg hTNonneg _))))
    hN.hEpsilonSumBound (mul_nonneg hMaxCNonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hMaxCNonneg (add_nonneg (mul_nonneg hMaxCNonneg hε) hScalePowNonneg)) (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg)) (Real.rpow_nonneg hNonnegN _)) hScalePowNonneg)) hN.hDeltaSumBound2 (mul_nonneg hMaxCNonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hMaxCNonneg (add_nonneg (mul_nonneg hMaxCNonneg hδ) hScalePowNonneg)) (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg)) (Real.rpow_nonneg hNonnegN _)) hScalePowNonneg))
    (by linarith [hN.hUAddLogLeUS]) (by linarith [hN.hULe6])
    (mul_nonneg hMaxCNonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg hMaxCNonneg (by positivity)) hErrorTermNonneg)) hScalePowNonneg) (div_nonneg hMaxCNonneg hTNonneg)) hScalePowNonneg))
    (mul_nonneg (mul_nonneg hMaxCNonneg (Nat.cast_nonneg _)) (div_nonneg hMaxCNonneg hTNonneg))
    (mul_nonneg (mul_nonneg hMaxCNonneg (Nat.cast_nonneg _)) (by positivity)) hN.hThirdSumBound S₃
  let finProductEquiv : Fin (N₀ * κ * N' * N'') ≃ ((Fin N₀ × Fin κ) × Fin N') × Fin N'' :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _))
  let e' : Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin (N₀ * κ * N' * N'') ≃ (((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'' :=
    (Equiv.prodCongr (Equiv.refl _) finProductEquiv).trans ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))) (Equiv.refl _)))
  let setupIndexEquiv : ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'') ≃ ((((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1) := Equiv.prodCongr e' (Equiv.refl _)
  have hFullIndexCard : (Fintype.card (((((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1)) : ℝ) =
      Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := by rw [Fintype.card_congr setupIndexEquiv]
  have hFullIndexSum : (∑ α : ((((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') × Fin (⌊cp * m / 2⌋₊ + 1),
      WeightSystem.wt (taperedBlockWeight ⌊cp * m / 2⌋₊ (shiftedHeight2 f α.1.1.1.1.1) α.2) η ⌊cp * m / 2⌋₊ 0 ⌈Real.log 1.9 / η⌉) =
      totalReplicatedBlockWeight η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f := by
    unfold totalReplicatedBlockWeight
    exact (Fintype.sum_equiv setupIndexEquiv _ _ fun α => rfl).symm
  have hc0 : (0 : ℝ) ≤ Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ (⌊cp * m / 2⌋₊ : ℝ) + 1 := by positivity
  letI : DecidableEq ((((Setup3 m ⌊cp * m / 2⌋₊ Λ × Fin N₀) × Fin κ) × Fin N') × Fin N'') := instDecidableEqProd
  obtain ⟨I', hI'⟩ := exists_step_data_reindex_approx e' S₄
  obtain ⟨I'', hNewISpec⟩ := exists_step_data_relax_same_family I'
    (D' := h * totalReplicatedBlockWeight η m ⌊cp * m / 2⌋₊ (N₀ * κ * N' * N'') f * (eq₂ * Real.log 2) +
      fixedBound * h * Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) * (E + sc.n ^ 2))
    (U' := U / 2)
    (R' := x * Real.sqrt (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (ν' := Real.sqrt (fixedBound * ⌊cp * m / 2⌋₊ * Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N''))))
    (by
      rw [hFullIndexSum, hFullIndexCard]
      have := mul_le_mul_of_nonneg_left hN.hLeftFactorLe
        (mul_nonneg (by linarith : (0 : ℝ) ≤ h) hc0)
      linarith)
    (by
      rw [hFullIndexCard, Real.sqrt_mul hr0]
      have := mul_le_mul_of_nonneg_right hN.hCardFactorLe (Real.sqrt_nonneg (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))
      linarith)
    hN.hSupportFinite
    (by
      rw [hFullIndexCard, show (max (max C₁ C₂) (max C₃ C₄)) * Real.sqrt ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ)) =
        Real.sqrt ((max (max C₁ C₂) (max C₃ C₄)) ^ 2 * ((⌊cp * m / 2⌋₊ + 1) * (Fintype.card (ReplicatedBlockIndex m ⌊cp * m / 2⌋₊ Λ (N₀ * κ * N' * N'')) : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMaxCNonneg]]
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_right hN.hCoeffLe4 hc0
      linarith)
    (by linarith [hN.hFinalAux2]) hN.hFinalFirst hN.hFinalSecond hN.hFinalThird hN.hFinalFourth
  refine ⟨I'', fun α => ζ (e' α.1, α.2), fun α => hζ _, ?_⟩
  rw [hNewISpec]
  have hIBoundAtZeta := hI' ζ _ hMResult
  refine fun X hX => (hIBoundAtZeta X hX).trans ?_
  rw [hFullIndexCard]
  exact mul_le_mul_of_nonneg_right hN.hSqrtFactorLe (Real.sqrt_nonneg _)

end ZetaTheory.DefectVanishesOn.BlockApproximation
