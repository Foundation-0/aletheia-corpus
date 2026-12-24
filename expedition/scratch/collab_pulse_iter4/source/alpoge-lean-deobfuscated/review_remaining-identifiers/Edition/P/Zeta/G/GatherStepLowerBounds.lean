/- Reading edition
Two estimates comparing pairings of a configuration's head term with its truncated block
sum and with a gathered weighted sum, each up to an inverse power error.
-/

module

public import P.Zeta.C.ComponentCenterBusemannLowerBound
public import P.Zeta.C.CopyAverageConcentration
public import P.Zeta.P.ProjectionInnerProductEstimates
public import P.Zeta.L.LiftApproximationAndVolume
public import P.Zeta.F.FixedSiteRayApproximation
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.C.ConfigurationSizeParameterChecks
public import P.Zeta.B.BarycenterProximityEstimate

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Barycenter CopyFrame

theorem head_minus_cut_le_gather (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.Y (E.embedScaled F.p) - E.S.b F.cutAtSix (E.embedScaled F.p) ≤
        E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X)) + E.g.β * (E.Z ^ k)⁻¹ := by
  exact pairing_diff_le_shift_add_error

set_option maxHeartbeats 800000 in
theorem gather_ge_pairing_sub_norms (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    E.Z ^ (2 * k + 20) ≤ F.M → (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) →
      E.S.b F.baseGather (E.S.nu2 (E.piSuffixProd F.σ F.r F.X)) -
          (Real.sqrt E.N₁)⁻¹ * norm2 F.baseGather * norm2 (E.piSuffixProd F.σ F.r F.X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X)) := by
  intro k
  obtain ⟨c1, h1⟩ := head_minus_cut_le_gather hH (2 * k + 21) (k + 3)
  obtain ⟨c2, h2⟩ := component_center_busemann_lower_bound hH (2 * k + 21) (k + 3)
  obtain ⟨comparisonThreshold, h3⟩ := pairing_cut_le_norm_sq_add_error hH (2 * k + 21) (k + 3)
  obtain ⟨trivialityThreshold, h4⟩ := trivialAbelianVariety hH (k + 3)
  obtain ⟨widthThreshold, h5⟩ := dist_barycenter_le_and_volume_zero hH (2 * k + 21) (3 * k + 26)
  obtain ⟨auxThreshold, hAuxBound⟩ := norm_mean_sq_le hH (2 * k + 21) (2 * k + 18)
  obtain ⟨growthThreshold, hGrowth⟩ := CopyFrameGathering.copy_frame_size_params (L := L)
  obtain ⟨powerThreshold, hPowerBound⟩ := norm_gather_sq_le (L := L)
  obtain ⟨sumThreshold, hSumBound⟩ := norm_sum_gather_le (L := L) (2 * k + 21)
  refine ⟨c1 + c2 + comparisonThreshold + trivialityThreshold + widthThreshold + auxThreshold + growthThreshold + powerThreshold + sumThreshold, fun E hE F hM1 hM2 => ?_⟩
  have hO : ∀ c', c' ≤ c1 + c2 + comparisonThreshold + trivialityThreshold + widthThreshold + auxThreshold + growthThreshold + powerThreshold + sumThreshold → E.withinBounds c' := fun c' h => hE.mono h
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := hZPos.ne'
  have hZPowPos : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos hZPos n
  have hInvZPowPos : ∀ n : ℕ, 0 < (E.Z ^ n)⁻¹ := fun n => inv_pos.2 (hZPowPos n)
  have hβ : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ hZPos).le
  have he0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := (mul_pos hβ (hInvZPowPos k)).le
  have hMRealPos : (0 : ℝ) < F.M := by have := F.hOneLeM7; positivity
  have hMRealLeZPow : (F.M : ℝ) ≤ E.Z ^ (2 * k + 21) := hM2
  obtain ⟨hX, hXs, -⟩ := (nondegenerate_pair_iff (E := F.X) (E' := fun ω k => F.coords3 k ω)).1 F.exists_uniform_multiplier_of_lifts
  obtain ⟨hFamilyComponent, -⟩ := (nondegenerate_family_iff (E := F.coords3)).1 hXs
  obtain ⟨hYSpec, hGrowthAux5, -, -, hCSpec⟩ := hGrowth E (hO growthThreshold (by omega)) F
  have hNormLeZ : norm2 F.baseGather ≤ E.Z :=
    Barycenter.le_of_sq_bound (normOf_nonneg _) hZPos.le (hPowerBound E (hO powerThreshold (by omega)) F.m F.q F.y F.X hYSpec hX)
  have hDistSqLeZSq : F.evalNorm ^ 2 ≤ E.Z ^ 2 := hPowerBound E (hO powerThreshold (by omega)) F.m F.q F.c F.X hCSpec hX
  have hCutNormLeZPow : norm2 F.cutAtSix ≤ E.Z ^ (2 * k + 22) := by
    have h := hSumBound E (hO sumThreshold (by omega)) (ν := Fin F.M) F.m (fun _ => F.y) (fun _ => F.q₁) F.coords3
      (by simpa using hMRealLeZPow) (fun _ => hGrowthAux5) hFamilyComponent
    rw [show 2 * k + 21 + 1 = 2 * k + 22 by ring] at h
    exact h
  obtain ⟨hD, hWidthAux⟩ := h5 E (hO widthThreshold (by omega)) F hMRealLeZPow
  have hV : ((E.Z ^ (k + 9))⁻¹) ^ 2 = (E.Z ^ (2 * k + 18))⁻¹ := by rw [inv_pow, ← pow_mul]; ring_nf
  have hZ2 : E.Z ^ 2 * (E.Z ^ (2 * k + 20))⁻¹ = (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [show E.Z ^ (2 * k + 20) = E.Z ^ (2 * k + 18) * E.Z ^ 2 by ring]; field_simp
  have hDistSqDivMLeInvZPow : F.evalNorm ^ 2 / F.M ≤ (E.Z ^ (2 * k + 18))⁻¹ := by
    rw [div_eq_mul_inv, ← hZ2]
    exact mul_le_mul hDistSqLeZSq (inv_anti₀ (hZPowPos _) hM1) (inv_nonneg.2 hMRealPos.le) (sq_nonneg _)
  have hAuxEstimate := hAuxBound E (hO auxThreshold (by omega)) F hMRealLeZPow
  have hNormLeTwoInvZPow : norm2 F.averageCopy ≤ 2 * (E.Z ^ (k + 9))⁻¹ := by
    refine Barycenter.le_of_sq_bound (normOf_nonneg _) (mul_pos two_pos (hInvZPowPos _)).le ?_
    rw [mul_pow, hV]
    nlinarith [hInvZPowPos (2 * k + 18)]
  have hScaledNormLe3 : (E.A : ℝ) * norm2 F.averageCopy ≤ E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    calc (E.A : ℝ) * norm2 F.averageCopy ≤ (E.g.β * E.Z) * (2 * (E.Z ^ (k + 9))⁻¹) := by
          rw [hA]; exact mul_le_mul_of_nonneg_left hNormLeTwoInvZPow (mul_pos hβ hZPos).le
      _ = E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
          rw [show E.Z ^ (k + 9) = E.Z ^ k * E.Z ^ 8 * E.Z by ring]; field_simp <;> ring
  have hBetaInvPowSplitThree : E.g.β * (E.Z ^ (k + 3))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹ := by
    rw [show E.Z ^ (k + 3) = E.Z ^ k * E.Z ^ 3 by ring, mul_inv]; ring
  have hBetaInvPowSplitLarge : E.g.β * (E.Z ^ (3 * k + 26))⁻¹ = E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ := by
    rw [show E.Z ^ (3 * k + 26) = E.Z ^ k * E.Z ^ (2 * k + 26) by ring, mul_inv]; ring
  rw [hBetaInvPowSplitLarge] at hD
  have hDistToPBound : dist F.imageBarycenter (E.embedScaled F.p) ≤
      E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ (2 * k + 26))⁻¹ + E.g.β * (E.Z ^ k)⁻¹ * (2 * (E.Z ^ 8)⁻¹) := by
    have h := dist_triangle F.imageBarycenter F.x' (E.embedScaled F.p)
    have h' := F.dist_to_scaled_center_le
    linarith
  have hVolumePZero : E.S.volume3 (E.embedScaled F.p) = 0 := scaled_center_volume_zero _
  have hVolumeXPrimeZero : E.S.volume3 F.x' = 0 := scaled_center_volume_zero _
  have hVolumeGatherZero : E.S.volume3 (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) = 0 := scaled_center_volume_zero _
  have hVolumeNuZero : E.S.volume3 (E.S.nu2 (E.piSuffixProd F.σ F.r F.X)) = 0 :=
    (E.S.stageFactor.center_properties (E.piSuffixProd F.σ F.r F.X) (E.piSuffixProd F.σ F.r F.X)).2.1
  have hGatherNuDistBound : dist (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) (E.S.nu2 (E.piSuffixProd F.σ F.r F.X)) ≤
      (Real.sqrt E.N₁)⁻¹ * norm2 (E.piSuffixProd F.σ F.r F.X) + E.g.β * (E.Z ^ (k + 3))⁻¹ :=
    h4 E (hO trivialityThreshold (by omega)) F.m F.r F.q F.σ F.X F.hOneLeM6 F.r_le F.m_le_Z F.m_le_n F.hAnti2 F.sigma_le F.shift_zero6
      F.gap_cases F.gap_le F.adm F.side F.q_le_integrated_column_dimension hX
  have ha := (le_abs_self _).trans (Barycenter.abs_pairing_sub_le_of_volume_zero F.baseGather hVolumeNuZero hVolumeGatherZero)
  have hNormMulNuGatherDistLe : norm2 F.baseGather * dist (E.S.nu2 (E.piSuffixProd F.σ F.r F.X)) (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) ≤
      norm2 F.baseGather * ((Real.sqrt E.N₁)⁻¹ * norm2 (E.piSuffixProd F.σ F.r F.X) + E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) := by
    rw [← hBetaInvPowSplitThree, dist_comm]; exact mul_le_mul_of_nonneg_left hGatherNuDistBound (normOf_nonneg _)
  have hBilinearDiffBound : ∀ j, E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) + (E.A : ℝ) * norm2 F.cutAtSix ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y (F.embeddedCopyPoint j) := fun j => h2 E (hO c2 (by omega)) F hMRealLeZPow j
  haveI : Nonempty E.S.stageFactor.T.toMeasuredLattice.X := ⟨E.S.nu2 0⟩
  have hw1 : ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hMRealPos.ne'
  have hUnivSumAux := Local2.BarycenterBounds.sum_mul_place_b_le_barycenter E.S.stageFactor F.Y Finset.univ
    (fun _ => ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹) F.embeddedCopyPoint (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) hw1
  have hb : E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) + (E.A : ℝ) * norm2 F.cutAtSix ^ 2 -
      E.g.β * (E.Z ^ (k + 3))⁻¹ ≤ E.S.b F.Y F.imageBarycenter := by
    refine le_trans ?_ hUnivSumAux
    calc _ = ∑ _j : Fin F.M, ((Finset.univ : Finset (Fin F.M)).card : ℝ)⁻¹ *
          (E.S.b F.baseGather (E.embedScaled (E.ℛ.evalOrZero F.fixedSiteWeight F.q F.X)) + (E.A : ℝ) * norm2 F.cutAtSix ^ 2 -
            E.g.β * (E.Z ^ (k + 3))⁻¹) := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hBilinearDiffBound j) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hc3 := (le_abs_self _).trans (F.busemann_difference_lipschitz hWidthAux hVolumePZero)
  have hBilinearUpper := (le_abs_self _).trans (Barycenter.abs_pairing_sub_le_of_volume_zero F.cutAtSix hWidthAux hVolumeXPrimeZero)
  have hComparisonEstimate := h3 E (hO comparisonThreshold (by omega)) F hMRealLeZPow
  have hBaseEstimate := h1 E (hO c1 (by omega)) F hMRealLeZPow
  have hNormMulBetaInvPowLe : norm2 F.baseGather * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) ≤ E.Z * (E.g.β * (E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_right hNormLeZ (mul_nonneg he0 (hInvZPowPos 3).le)
  have hNormMulDistLe := mul_le_mul hNormLeZ hDistToPBound dist_nonneg hZPos.le
  have hCutNormMulDistLe := mul_le_mul hCutNormLeZPow hD dist_nonneg (hZPowPos _).le
  have n1 : E.Z * (E.Z ^ 3)⁻¹ = (E.Z ^ 2)⁻¹ := by field_simp <;> ring
  have hZMulInvLargePowLeInvSq : E.Z * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (Barycenter.inv_pow_le_inv_pow_of_le hOneLeZ (by omega : 3 ≤ 2 * k + 26)) hZPos.le).trans n1.le
  have hZMulInvEighthLeInvSq : E.Z * (E.Z ^ 8)⁻¹ ≤ (E.Z ^ 2)⁻¹ :=
    (mul_le_mul_of_nonneg_left (Barycenter.inv_pow_le_inv_pow_of_le hOneLeZ (by norm_num : 3 ≤ 8)) hZPos.le).trans n1.le
  have hZPowMulInvPowLeInvSq : E.Z ^ (2 * k + 22) * (E.Z ^ (2 * k + 26))⁻¹ ≤ (E.Z ^ 2)⁻¹ := by
    rw [show E.Z ^ (2 * k + 26) = E.Z ^ (2 * k + 22) * E.Z ^ 4 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (hZPowPos _).ne', one_mul]
    exact Barycenter.inv_pow_le_inv_pow_of_le hOneLeZ (by norm_num)
  have hInvCubeLeInvSq : (E.Z ^ 3)⁻¹ ≤ (E.Z ^ 2)⁻¹ := Barycenter.inv_pow_le_inv_pow_of_le hOneLeZ (by norm_num)
  have hInvSqLeInvEight : (E.Z ^ 2)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  have hScaledZInvCubeLe := mul_le_mul_of_nonneg_left n1.le he0
  have hScaledZInvLargePowLe := mul_le_mul_of_nonneg_left hZMulInvLargePowLeInvSq he0
  have hScaledZInvEighthLe := mul_le_mul_of_nonneg_left hZMulInvEighthLeInvSq he0
  have hScaledPowRatioLe := mul_le_mul_of_nonneg_left hZPowMulInvPowLeInvSq he0
  have hScaledInvCubeLe := mul_le_mul_of_nonneg_left hInvCubeLeInvSq he0
  have hScaledInvSqLe := mul_le_mul_of_nonneg_left hInvSqLeInvEight he0
  linarith [ha, hb, hc3, hBilinearUpper, hComparisonEstimate, hBaseEstimate, hNormMulNuGatherDistLe, hNormMulDistLe, hCutNormMulDistLe, hNormMulBetaInvPowLe, hScaledZInvCubeLe, hScaledZInvLargePowLe, hScaledZInvEighthLe, hScaledPowRatioLe, hScaledInvCubeLe, hScaledInvSqLe, hBetaInvPowSplitThree]

end ZetaTheory.ZeroDensityData2

end
