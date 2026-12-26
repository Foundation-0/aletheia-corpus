/- Reading edition
Shows that for each copy index, the pairing of the reindexed gathered sum with its scaled
shifted embedding is bounded above by the frame target pairing up to an inverse-power
error.
-/

module
public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.C.CopyFrameShiftedVariableNondegeneracy
public import P.Zeta.C.CopyFrameProfileAdmissibility
public import P.Zeta.C.CopyFrameIntegerLiftAddition
public import P.Zeta.C.CopyFrameGatheredSumExtraction
public import P.Zeta.D.DominatedProfileSignedShiftStability
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError
public import P.Zeta.S.SingleGatherNormEstimate
public import P.Zeta.C.CoverWeightsAndGramErrorBounds
public import P.ZeroEstimates.G.GaussianTruncationLocalApproximation
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_reindexed_le_frame_target (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b (gatherWithCopies F (reindex2 F j)) (E.embedScaled (combinedCopyGather F (reindex2 F j))) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.embeddedCopyPoint j) := by
  intro κ k
  obtain ⟨cF, hF⟩ := ZetaTheory.ZeroDensityData2.CopyFrameGathering.copy_frame_size_params (L := L)
  obtain ⟨constZero, hW⟩ := ZetaTheory.ZeroDensityData2.CopyFrameGathering.lift_reindexed_add_error_le (L := L)
  obtain ⟨cN, hN⟩ := ZetaTheory.ZeroDensityData2.ExistenceBounds.GatherNormEstimates.norm_gather_at_le_scale (L := L)
  obtain ⟨constGrowth, hGrowthBound⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) (k + κ + 7)
  refine ⟨max (max (max cF constZero) (max cN constGrowth)) 1, ?_⟩
  intro E hE F hM j
  obtain ⟨hShiftX, hShiftY, hSizeParams, hParamsSpec, hfc⟩ := hF E (hE.mono (by omega)) F
  have hWBound := hW E (hE.mono (by omega)) F j
  have hε := hGrowthBound E (hE.mono (by omega))
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hChainY : ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.y := ⟨hShiftX.1, hShiftX.2.1, E.g, E.width_params_exist, E.hAdmit, hShiftX.2.2.2.1⟩
  have hChainRate : ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.exceptionRateNNReal := ⟨hSizeParams.1, hSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, hSizeParams.2.2.2.1⟩
  have hParamsValid : ShiftChainCondition E.w E.sc E.depth6 E.B F.m F.s := ⟨hParamsSpec.1, hParamsSpec.2.1, E.g, E.width_params_exist, E.hAdmit, hParamsSpec.2.2.2.1⟩
  have hUX : Uniform2 F.X := nondegenerate_fst_of_pair (E' := fun ω k => F.coords3 k ω) F.exists_uniform_multiplier_of_lifts
  have hNondegFamily3 : Uniform2 (fun ω k => F.coords3 k ω) := nondegenerate_snd_of_pair (E := F.X) (E' := fun ω k => F.coords3 k ω) F.exists_uniform_multiplier_of_lifts
  have hNondegCoords2 : ∀ i : Fin F.M, Uniform2 (F.coords3 i) := by
    intro i
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : Fin F.M => ResidueVector E.w.D F.q₁) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    exact Uniform2.comp hNondegFamily3 (uniform_fibers_surjective_add_hom _ hs)
  have hPairNondeg : Uniform2 (pair2 F.X (F.coords3 j)) := by
    have hs : Function.Surjective ((AddMonoidHom.fst (ResidueVector E.w.D F.q) (Fin F.M → ResidueVector E.w.D F.q₁)).prod
        ((Pi.evalAddMonoidHom (fun _ : Fin F.M => ResidueVector E.w.D F.q₁) j).comp (AddMonoidHom.snd _ _))) :=
      fun y => ⟨(y.1, fun _ => y.2), rfl⟩
    exact Uniform2.comp F.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom _ hs)
  have hReindexNondeg : Uniform2 (reindex2 F j) := nondegenerate_fst_of_pair (E' := fun ω k => F.coords3 k ω) (nondegenerate_shifted_with_copies F j)
  have hCompareY := ZetaTheory.RealizationSystem.dist_shift_box_add_of_profile_le E.ℛ (a := F.y) (a' := F.y) hc1 hChainY hChainY (fun _ _ _ => le_rfl)
    hShiftX.2.2.2.2 hShiftY.2.2.2.2 hShiftX.2.2.2.2 hPairNondeg hReindexNondeg 1 (Or.inl rfl) hWBound
  have hCompareRate := ZetaTheory.RealizationSystem.dist_shift_box_add_of_profile_le E.ℛ (a := F.exceptionRateNNReal) (a' := F.s) hc1 hChainRate hParamsValid
    (ZetaTheory.ZeroDensityData2.CopyFrameGathering.exception_profile_le_s F)
    hSizeParams.2.2.2.2 hParamsSpec.2.2.2.2 hSizeParams.2.2.2.2 hPairNondeg hReindexNondeg 1 (Or.inl rfl) hWBound
  have hShiftResult := ZetaTheory.ZeroDensityData2.CopyFrameGathering.gather_box_sum_extract_term F hShiftX hShiftY F.X F.exists_uniform_multiplier_of_lifts j
  have hReindexY := ZetaTheory.ZeroDensityData2.CopyFrameGathering.gather_box_sum_extract_term F hShiftX hShiftY (reindex2 F j) (nondegenerate_shifted_with_copies F j) j
  have hParamResult := ZetaTheory.ZeroDensityData2.CopyFrameGathering.gather_box_sum_extract_term F hSizeParams hParamsSpec F.X F.exists_uniform_multiplier_of_lifts j
  have hReindexRate := ZetaTheory.ZeroDensityData2.CopyFrameGathering.gather_box_sum_extract_term F hSizeParams hParamsSpec (reindex2 F j) (nondegenerate_shifted_with_copies F j) j
  set ε := E.sc.e * E.sc.T ^ 2 with hDeltaDef4
  have hDistY : dist (gatherWithCopies F (reindex2 F j)) F.Y ≤ ε := by
    show dist (E.ℛ.evalOrZero F.y F.q (reindex2 F j) ⊞₂ coneSum Finset.univ (fun k => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k)))
      (E.ℛ.evalOrZero F.y F.q F.X ⊞₂ coneSum Finset.univ (fun k => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k))) ≤ ε
    rw [hReindexY, hShiftResult]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hCompareY
  set u' := combinedCopyGather F (reindex2 F j) with hu'
  set u := F.p ⊞₂ F.gatheredCopy j with hu
  have hDistUU : dist u' u ≤ ε := by
    show dist ((E.ℛ.evalOrZero F.exceptionRateNNReal F.q (reindex2 F j) ⊞₂ coneSum Finset.univ (fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k))) ⊞₂
        E.ℛ.evalOrZero F.c F.q (reindex2 F j))
      ((E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X ⊞₂ coneSum Finset.univ (fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k))) ⊞₂
        E.ℛ.evalOrZero F.c F.q (reindex2 F j)) ≤ ε
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero, hReindexRate, hParamResult]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hCompareRate
  have nb : ∀ x y : E.w.W.M.F, norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
    intro x y
    show dist (x ⊞₂ y) 0 ≤ dist x 0 + dist y 0
    calc dist (x ⊞₂ y) 0 = dist (x ⊞₂ y) (0 ⊞₂ 0) := by rw [zero_box]
      _ ≤ dist x 0 + dist y 0 := dist_box_eq_of_compatible _ _ _ _
  have hEMono : E.withinBounds cN := hE.mono (by omega)
  have hAllA : ∀ (a : GaloisWeightFamily L), E.SizeParams F.m a F.q₁ →
      norm2 (coneSum Finset.univ fun i => E.ℛ.evalOrZero a F.q₁ (F.coords3 i)) ≤ F.M * E.Z ^ 2 := by
    intro a ha
    refine (ZetaTheory.ZeroDensityData2.CoverEstimates.norm_from_zero_finset_box_sum_le2 _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hN E hEMono F.m F.q₁ a (F.coords3 i) ha (hNondegCoords2 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set N : ℝ := ((F.M : ℝ) + 2) * E.Z ^ 2 with hNEq3
  have hZ2 : 0 ≤ E.Z ^ 2 := sq_nonneg _
  have hNormY : norm2 F.Y ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E hEMono F.m F.q F.y F.X hShiftX hUX
    have h2 : norm2 F.cutAtSix ≤ F.M * E.Z ^ 2 := hAllA F.y hShiftY
    show norm2 (E.ℛ.evalOrZero F.y F.q F.X) + norm2 F.cutAtSix ≤ N
    rw [hNEq3]
    nlinarith
  have hNormU : norm2 u' ≤ N := by
    refine (nb _ _).trans ?_
    have h1 := hN E hEMono F.m F.q F.exceptionRateNNReal (reindex2 F j) hSizeParams hReindexNondeg
    have h2 := hAllA F.s hParamsSpec
    have h3 := hN E hEMono F.m F.q F.c (reindex2 F j) hfc hReindexNondeg
    have h4 := nb (E.ℛ.evalOrZero F.exceptionRateNNReal F.q (reindex2 F j)) (shiftCopiesGather F)
    show norm2 (E.ℛ.evalOrZero F.exceptionRateNNReal F.q (reindex2 F j) ⊞₂ shiftCopiesGather F) + norm2 (E.ℛ.evalOrZero F.c F.q (reindex2 F j)) ≤ N
    have h2' : norm2 (shiftCopiesGather F) ≤ F.M * E.Z ^ 2 := h2
    rw [hNEq3]
    nlinarith
  have hVolumeUPrime : E.S.stageFactor.volume3 (E.embedScaled u') = 0 := ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero E.S.stageFactor _
  have hVolumeU : E.S.stageFactor.volume3 (E.embedScaled u) = 0 := ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero E.S.stageFactor _
  have hL := E.S.stageFactor.abs_pairing_sub_le_dist (gatherWithCopies F (reindex2 F j)) F.Y hVolumeUPrime
  have hR := E.S.stageFactor.abs_pairing_sub_le_norm F.Y hVolumeUPrime hVolumeU
  have hDistOrigin : dist (E.embedScaled u') ImportedChain.o ≤ E.A * N := by
    refine le_trans (le_of_eq (E.S.stageFactor.dist_center_origin _)) ?_
    refine (Filtration2.norm_truncation_le E.S.stageFactor.mass_eq_one _).trans ?_
    rw [normOf_smul]
    exact mul_le_mul_of_nonneg_left hNormU (NNReal.coe_nonneg _)
  have hdn : dist (E.embedScaled u') (E.embedScaled u) ≤ E.A * ε := by
    refine (ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.center_dist_le E.S.stageFactor _ _).trans ?_
    rw [MetricCone.dist_smul_smul2]
    exact mul_le_mul_of_nonneg_left hDistUU (NNReal.coe_nonneg _)
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hDistY
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hBetaPos : 0 < E.g.β := by
    obtain ⟨⟨_, hW'⟩, _⟩ := E.width_params_exist
    obtain ⟨_, _, hBetaSpec, _, _⟩ := hW'
    have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
    linarith [(one_le_pow₀ hOneLeT : (1 : ℝ) ≤ E.sc.T ^ E.depth6), hBetaSpec]
  have hA : (E.A : ℝ) ≤ E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity)]
  have hANonneg : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have hNNonneg : 0 ≤ N := by positivity
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.hOneLeM7
  have hNLe : N ≤ 3 * E.Z ^ κ * E.Z ^ 2 := by
    rw [hNEq3]
    nlinarith
  have hTwelveLe : (12 : ℝ) ≤ E.Z ^ 4 := by
    have : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 4]
  have hfin : 4 * E.A * N * ε ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * E.A * N * ε ≤ 4 * (E.g.β * E.Z) * (3 * E.Z ^ κ * E.Z ^ 2) * (E.Z ^ (k + κ + 7))⁻¹ := by
          gcongr
      _ = 12 * E.g.β * (E.Z ^ k * E.Z ^ 4)⁻¹ := by
          field_simp
          ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
          have h4 : 12 * (E.Z ^ 4)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            exact hTwelveLe
          rw [mul_inv]
          calc 12 * E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 4)⁻¹) = E.g.β * (E.Z ^ k)⁻¹ * (12 * (E.Z ^ 4)⁻¹) := by ring
            _ ≤ E.g.β * (E.Z ^ k)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h4 (mul_nonneg hBetaPos.le (by positivity))
            _ = E.g.β * (E.Z ^ k)⁻¹ := by ring
  have key : E.S.b (gatherWithCopies F (reindex2 F j)) (E.embedScaled u') - E.S.b F.Y (E.embedScaled u) ≤ 4 * E.A * N * ε := by
    have e1 : E.S.b (gatherWithCopies F (reindex2 F j)) (E.embedScaled u') - E.S.b F.Y (E.embedScaled u') ≤
        2 * dist (gatherWithCopies F (reindex2 F j)) F.Y * dist (E.embedScaled u') ImportedChain.o := (abs_le.mp hL).2
    have e2 : E.S.b F.Y (E.embedScaled u') - E.S.b F.Y (E.embedScaled u) ≤
        2 * norm2 F.Y * dist (E.embedScaled u') (E.embedScaled u) := (abs_le.mp hR).2
    have t1 : 2 * dist (gatherWithCopies F (reindex2 F j)) F.Y * dist (E.embedScaled u') ImportedChain.o ≤ 2 * ε * (E.A * N) := by
      gcongr
    have t2 : 2 * norm2 F.Y * dist (E.embedScaled u') (E.embedScaled u) ≤ 2 * N * (E.A * ε) := by
      gcongr
    nlinarith
  show E.S.b (gatherWithCopies F (reindex2 F j)) (E.embedScaled u') - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (E.embedScaled u)
  linarith

end ZetaTheory.ZeroDensityData2.CopyFrameShift

end
