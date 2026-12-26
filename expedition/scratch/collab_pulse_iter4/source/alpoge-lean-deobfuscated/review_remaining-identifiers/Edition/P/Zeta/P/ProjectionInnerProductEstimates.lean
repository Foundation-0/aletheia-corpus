/- Reading edition
Identifies the amplitude constant, proves a near-maximizer inner-product inequality in the
cone, and combines them to bound differences of pairing values at the configuration's
columns from below and above.
-/

module

public import P.Zeta.C.CopyFrameDefinitions
public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.T.TwoValueWeightFamilyEstimates
public import P.Zeta.G.GramBoundForWeightedCombination
public import P.Zeta.I.IndicatorProfileGramComparison
public import P.Zeta.R.RowMixingInterpolation
public import P.Zeta.C.CopyFrameMomentNormAndGramBounds
public import P.Zeta.B.BusemannAlmostAdditivityBounds
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.R.ReductionGramMonotonicity
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem CopyFrameBounds.coe_amplitude_eq (E : ZeroDensityData2 L) : (E.A : ℝ) = E.g.β * E.Z := by
  unfold ZeroDensityData2.A
  exact Real.coe_toNNReal _ (mul_nonneg E.g.betaPos.le (le_trans (by norm_num) E.hundred_le))

theorem CopyFrameBounds.graded_piece_map_le (E : ZeroDensityData2 L) (k : ℕ) :
    (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.betaPos
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos hZPos k)
  set zInv : ℝ := E.Z⁻¹ with hzi
  have hZInvPos : 0 < zInv := inv_pos.mpr hZPos
  have hInvZSmall : zInv ≤ 1 / 100 := by
    rw [hzi]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hZMulInv : E.Z * zInv = 1 := mul_inv_cancel₀ hZPos.ne'
  have hw : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * zInv * zInv := by
    rw [hzi, pow_add, mul_inv, pow_two, mul_inv]; ring
  rw [CopyFrameBounds.coe_amplitude_eq, hw]
  have hZInvQuad : zInv + 2 * (zInv * zInv) ≤ 1 := by nlinarith
  have hbe : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h1 : E.g.β * E.Z * ((E.Z ^ k)⁻¹ * zInv * zInv) = E.g.β * (E.Z ^ k)⁻¹ * zInv := by
    linear_combination (E.g.β * (E.Z ^ k)⁻¹ * zInv) * hZMulInv
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left hZInvQuad hbe]

theorem CopyFrameBounds.inner_le_of_near_maximizer {K : Type} [Field K] {N : FiniteRankModel.{0} K} {ξ α k ζ : N.F} {t : ℝ≥0} (ht : 1 ≤ t)
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hd : dist ξ α ≤ norm2 k) (hk : norm2 k ^ 2 - e ≤ pairing2 ξ k)
    (hα : pairing2 α (ζ ⊞₂ t • k) ≤ (1 + t) * e + R * e) :
    pairing2 ξ ζ ≤ pairing2 k ζ + norm2 ζ ^ 2 / (2 * t) + 2 * t * ((2 + R) * e) := by
  have hTPos : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have hOneLeT : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine ZetaTheory.ImportedHeightTransferSite.gram_cone_eq_block_min_gram2 hTPos hd ?_ ?_
  · nlinarith [mul_nonneg hR he]
  · have h := mul_nonneg (sub_nonneg.2 hOneLeT) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) he)
    nlinarith

theorem CopyFrameBounds.inv_combination_le_eight_inv {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    (D ^ 3 * W ^ 2)⁻¹ + D ^ 2 / (2 * (D ^ 2 * W)) + 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) ≤
      8 * W⁻¹ := by
  have hD0 : 0 < D := by linarith
  have hWPos : 0 < W := by linarith
  have hOneLeDCube : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD
  have h1 : (D ^ 3 * W ^ 2)⁻¹ ≤ W⁻¹ := by
    apply inv_anti₀ hWPos
    nlinarith
  have h2 : D ^ 2 / (2 * (D ^ 2 * W)) = W⁻¹ / 2 := by
    field_simp
  have h3 : 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) = (4 / D + 2) * W⁻¹ := by
    field_simp
    ring
  have h4 : 4 / D ≤ 4 := div_le_self (by norm_num) hD
  have hWInvNonneg : 0 ≤ W⁻¹ := by positivity
  rw [h2, h3]
  nlinarith

theorem CopyFrameBounds.pow_factorizations_and_inv_pow_bounds {Z : ℝ} (hDataZ : 100 ≤ Z) (N k : ℕ) :
    Z ^ (2 * N + k + 6) = (Z ^ N) ^ 2 * Z ^ (k + 6) ∧ Z ^ (3 * N + 2 * k + 12) = (Z ^ N) ^ 3 * (Z ^ (k + 6)) ^ 2 ∧
      8 * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ ∧ Z * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ := by
  have hZPos : 0 < Z := by linarith
  have hW : Z ^ (k + 6) = Z ^ (k + 2) * Z ^ 4 := by rw [← pow_add]
  have hP : 0 < Z ^ (k + 2) := pow_pos hZPos _
  have hEightLeZPow : 8 ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hDataZ 4]
  have hZLeZPow : Z ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hDataZ 3]
  refine ⟨by rw [← pow_mul, ← pow_add]; congr 1; ring, by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ?_, ?_⟩
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have hEightInvLe : 8 * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hEightLeZPow
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hEightInvLe hi.le]
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h4 : Z * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZLeZPow
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]

set_option maxHeartbeats 800000 in
theorem amplitude_width_le_pairing_diff (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, (E.A : ℝ) * F.varianceTerm - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (F.gatheredCopy j) (F.embeddedCopyPoint j) - E.S.b F.averageCopy (F.embeddedCopyPoint j) := by
  intro κ k
  obtain ⟨κ', cN, hCountSpec⟩ := CopyFrameBounds.copyFrame_moment_and_norm_bounds (L := L) κ
  obtain ⟨cWeight, hWeightSpec6⟩ := combination_flat_and_norm_le (L := L) κ
  obtain ⟨cNorm, hCNorm⟩ := column_norm_eq_base (L := L)
  obtain ⟨cSize, hSizeSpec9⟩ := exists_const_size_conditions (L := L)
  obtain ⟨cPower, hP⟩ := CopyFrameBounds.copyFrame_gram_lower_bounds hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cPointBound, hConstSpec4⟩ := dist_scaled_combination_le hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cPoint, hConstSpec3⟩ := gram_total_column_le hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨stableLevel, hSt⟩ := gram_gather_combination_le hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cThreshold3, hU⟩ := busemann_nu_le_gram_reduce (L := L) (κ + 1) (k + 2)
  refine ⟨cN + cWeight + cNorm + cSize + cPower + cPointBound + cPoint + stableLevel + cThreshold3, fun E hE F hM j => ?_⟩
  have hWithinBounds4 : ∀ c', c' ≤ cN + cWeight + cNorm + cSize + cPower + cPointBound + cPoint + stableLevel + cThreshold3 → E.withinBounds c' := fun _ h => hE.mono h
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨hOneLePow5, hpow2, hWBound13, hBoundChain⟩ := CopyFrameBounds.pow_factorizations_and_inv_pow_bounds hDataZ N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, -, hnp, -⟩ := hCountSpec E (hWithinBounds4 cN (by omega)) F hM
  obtain ⟨hSizeFirst, -, -, -⟩ := hSizeSpec9 E (hWithinBounds4 cSize (by omega)) F
  have hSizeParams8 : E.SizeParams F.m F.exceptionRateNNReal F.q := hSizeFirst F.exceptionRateNNReal (by simp) F.q (by simp)
  have hSizeParams : E.SizeParams F.m F.s F.q := hSizeFirst F.s (by simp) F.q (by simp)
  obtain ⟨-, -, -, hRateOn, -⟩ := hSizeParams8
  obtain ⟨-, -, -, hStabilityAux, -⟩ := hSizeParams
  have hC := hWeightSpec6 E (hWithinBounds4 cWeight (by omega)) F hM 1 le_rfl
  rw [F.combination_one_eq_total] at hC
  obtain ⟨-, hCMid, hCLast⟩ := hC
  have hs1 : (Pi.single j (1 : ℝ≥0) : Fin F.M → ℝ≥0) ≤ 1 := by
    intro i; simp only [Pi.one_apply, Pi.single_apply]; split_ifs <;> simp
  have hSingleBound := hWeightSpec6 E (hWithinBounds4 cWeight (by omega)) F hM (Pi.single j 1) hs1
  rw [F.combination_single_eq_column j] at hSingleBound
  obtain ⟨-, hNormProp, -⟩ := hSingleBound
  have hNormEq : norm2 (F.gatheredCopy j) = F.evalNorm := hCNorm E (hWithinBounds4 cNorm (by omega)) F j
  obtain ⟨hPointwise9, -⟩ := hP E (hWithinBounds4 cPower (by omega)) F hM
  have hPointwiseJ := hPointwise9 j
  have hu0 : (F.p ⊞₂ F.gatheredCopy j).mean2 = 0 := by rw [Filtration2.degree_box, hp0, hNormProp, add_zero]
  have hpi := hConstSpec3 E (hWithinBounds4 cPoint (by omega)) F hM j
  obtain ⟨tt, hDistinct⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have hOneLeTT : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, hDistinct]; exact one_le_pow₀ hOneLeZ
  have hMLe11 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  have hpb := hConstSpec4 E (hWithinBounds4 cPointBound (by omega)) F hMLe11 j tt hOneLeTT hDistinct.le
  have hwt : (fun i : Fin F.M => if i = j then (1 : ℝ≥0) else (1 + tt)⁻¹) ≤ 1 := by
    intro i
    simp only [Pi.one_apply]
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ le_self_add
  have hst := hSt E (hWithinBounds4 stableLevel (by omega)) F hM F.exceptionRateNNReal F.s _ hRateOn hStabilityAux (profile_pointwise_bounds F).2.1 (fun _ _ _ => le_rfl) hwt
  have hst' : pairing2 (E.S.reduce2 F.p) (E.S.reduce2 (F.weightedCopySum fun i => if i = j then 1 else (1 + tt)⁻¹)) ≤
      (E.Z ^ (3 * N + 2 * k + 12))⁻¹ := hst
  have hx : F.embeddedCopyPoint j = E.S.nu2 (E.A • (F.p ⊞₂ F.gatheredCopy j)) := rfl
  have h2 := hU E (hWithinBounds4 cThreshold3 (by omega)) F.C (F.p ⊞₂ F.gatheredCopy j) hCMid hu0 hCLast
  rw [← hx] at h2
  have hb : pairing2 (F.gatheredCopy j).center2 (E.A • (F.p ⊞₂ F.gatheredCopy j)).center2 ≤ E.S.b (F.gatheredCopy j) (F.embeddedCopyPoint j) :=
    (E.S.stageFactor.inner_le_busemann _ _).1
  rw [ZeroEstimates.centered_of_first_moment_zero hNormProp, Filtration2.truncation_smul, ZeroEstimates.centered_of_first_moment_zero hu0, inner_smul_right2] at hb
  have hDistEq := inner_box_left_of_compatible (F.gatheredCopy j) F.p (F.gatheredCopy j)
  rw [inner_self, hNormEq] at hDistEq
  have hScaledB : E.S.b F.averageCopy (F.embeddedCopyPoint j) = (F.M : ℝ)⁻¹ * E.S.b F.C (F.embeddedCopyPoint j) := by
    have h := E.S.stageFactor.busemann_smul_shift ((F.M : ℝ≥0)⁻¹) 0 F.C (F.embeddedCopyPoint j)
    rw [Filtration2.translate_zero] at h
    simpa [CopyFrame.averageCopy] using h
  have hd : dist (E.S.reduce2 (F.p ⊞₂ F.gatheredCopy j)) (E.S.reduce2 F.p) ≤ norm2 (E.S.reduce2 (F.gatheredCopy j)) := by
    calc _ ≤ dist (F.p ⊞₂ F.gatheredCopy j) F.p := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _
      _ = norm2 (F.gatheredCopy j) := by rw [dist_comm, dist_self_box]
      _ = _ := (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S _).symm
  have hBitStep := AdditiveCouplingBounds.norm_sq_add_gram_le_gram_reduce_box E.S (F.gatheredCopy j) F.p
  rw [box_comm (F.gatheredCopy j) F.p] at hBitStep
  have hNormCLe : norm2 F.C ≤ E.Z ^ N := hCLast.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  have hNormPLe : norm2 F.p ≤ E.Z ^ N := hnp.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ hOneLeZ
  have hOneLeW3 : (1 : ℝ) ≤ W := one_le_pow₀ hOneLeZ
  have hOneLeDCube : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have hELeWInv : e ≤ W⁻¹ := by
    rw [heq]
    exact inv_anti₀ (by positivity)
      ((le_self_pow₀ hOneLeW3 (by norm_num : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) hOneLeDCube))
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have hBetaPos5 : 0 ≤ E.g.β := E.g.betaPos.le
  have hk : norm2 (E.S.reduce2 (F.gatheredCopy j)) ^ 2 - e ≤ pairing2 (E.S.reduce2 (F.p ⊞₂ F.gatheredCopy j)) (E.S.reduce2 (F.gatheredCopy j)) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
    linarith
  have hα : pairing2 (E.S.reduce2 F.p) (E.S.reduce2 F.C ⊞₂ tt • E.S.reduce2 (F.gatheredCopy j)) ≤ (1 + tt) * e + D * e := by
    have h1 := AuxiliaryTheory.MetricCone.inner_sub_le_norm_mul_dist (E.S.reduce2 F.p) (E.S.reduce2 F.C ⊞₂ tt • E.S.reduce2 (F.gatheredCopy j))
      ((1 + tt) • E.S.reduce2 (F.weightedCopySum fun i => if i = j then 1 else (1 + tt)⁻¹))
    rw [inner_smul_right2] at h1
    have hDecompNormPLe : norm2 (E.S.reduce2 F.p) ≤ D := by rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]; exact hNormPLe
    have h3 := mul_le_mul hDecompNormPLe hpb dist_nonneg (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := CopyFrameBounds.inner_le_of_near_maximizer (ξ := E.S.reduce2 (F.p ⊞₂ F.gatheredCopy j)) (α := E.S.reduce2 F.p)
    (k := E.S.reduce2 (F.gatheredCopy j)) (ζ := E.S.reduce2 F.C) hOneLeTT he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [hDistinct, hOneLePow5] at hcone
  have hDecompNormCSqLe : norm2 (E.S.reduce2 F.C) ^ 2 ≤ D ^ 2 := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
    exact pow_le_pow_left₀ (normOf_nonneg _) hNormCLe 2
  have hq : norm2 (E.S.reduce2 F.C) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right hDecompNormCSqLe (by positivity)
  have hRewrittenBound := CopyFrameBounds.inv_combination_le_eight_inv hD1 hOneLeW3
  rw [← heq] at hRewrittenBound
  have hDistSqLe : pairing2 (E.S.reduce2 (F.gatheredCopy j)) (E.S.reduce2 F.C) ≤ F.evalNorm ^ 2 + e := by rw [inner_comm]; exact hpi
  have hI : pairing2 (E.S.reduce2 F.C) (E.S.reduce2 (F.p ⊞₂ F.gatheredCopy j)) ≤ F.evalNorm ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [inner_comm]
    linarith
  have hAeLe : (E.A : ℝ) * e ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    rw [CopyFrameBounds.coe_amplitude_eq]
    have h1 : E.Z * e ≤ E.Z * W⁻¹ := mul_le_mul_of_nonneg_left hELeWInv hZPos.le
    have := mul_le_mul_of_nonneg_left (h1.trans hBoundChain) hBetaPos5
    linarith
  have hLowerB : (E.A : ℝ) * F.evalNorm ^ 2 - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤ E.S.b (F.gatheredCopy j) (F.embeddedCopyPoint j) := by
    have := mul_le_mul_of_nonneg_left (show F.evalNorm ^ 2 - e ≤ pairing2 (F.gatheredCopy j) (F.p ⊞₂ F.gatheredCopy j) by linarith) ha0
    linarith
  have hLowDigitSum2 := CopyFrameBounds.graded_piece_map_le E k
  rw [hScaledB]
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.hOneLeM7
  have hMInvNonneg : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
  have hInvMLeOne : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hUpperB : E.S.b F.C (F.embeddedCopyPoint j) ≤ (E.A : ℝ) * F.evalNorm ^ 2 + ((E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hI ha0
    linarith
  have hMb := mul_le_mul_of_nonneg_left hUpperB hMInvNonneg
  have hM2 := mul_le_mul_of_nonneg_right hInvMLeOne
    (show 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹ by positivity)
  have hρ : (E.A : ℝ) * F.varianceTerm = (E.A : ℝ) * F.evalNorm ^ 2 - (F.M : ℝ)⁻¹ * ((E.A : ℝ) * F.evalNorm ^ 2) := by
    simp only [CopyFrame.varianceTerm]; ring
  rw [hρ]
  linarith

set_option maxHeartbeats 800000 in
theorem pairing_cut_le_norm_sq_add_error (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.cutAtSix F.x' ≤ (E.A : ℝ) * norm2 F.cutAtSix ^ 2 + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨κ', cN, hCountSpec⟩ := CopyFrameBounds.copyFrame_moment_and_norm_bounds (L := L) κ
  obtain ⟨cWeight, hWeightSpec6⟩ := combination_flat_and_norm_le (L := L) κ
  obtain ⟨cSize, hSizeSpec9⟩ := exists_const_size_conditions (L := L)
  obtain ⟨cPower, hP⟩ := CopyFrameBounds.copyFrame_gram_lower_bounds hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cMatrix, hConstSpec⟩ := mixed_interpolation_bound hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨stableLevel, hSt⟩ := gram_gather_combination_le hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cPair, hConstSpec2⟩ := gram_bounds_via_box_sum_norm_sq hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨cThreshold3, hU⟩ := busemann_nu_le_gram_reduce (L := L) κ' (k + 2)
  refine ⟨cN + cWeight + cSize + cPower + cMatrix + stableLevel + cPair + cThreshold3, fun E hE F hM => ?_⟩
  have hWithinBounds4 : ∀ c', c' ≤ cN + cWeight + cSize + cPower + cMatrix + stableLevel + cPair + cThreshold3 → E.withinBounds c' := fun _ h => hE.mono h
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨hOneLePow5, hpow2, hWBound13, hBoundChain⟩ := CopyFrameBounds.pow_factorizations_and_inv_pow_bounds hDataZ N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, hPProp, hnp, hPLast⟩ := hCountSpec E (hWithinBounds4 cN (by omega)) F hM
  obtain ⟨hSizeFirst, -, -, -⟩ := hSizeSpec9 E (hWithinBounds4 cSize (by omega)) F
  have hSizeParams8 : E.SizeParams F.m F.exceptionRateNNReal F.q := hSizeFirst F.exceptionRateNNReal (by simp) F.q (by simp)
  obtain ⟨-, -, -, hRateOn, -⟩ := hSizeParams8
  have hUniformLeOne : (fun _ : Fin F.M => (F.M : ℝ≥0)⁻¹) ≤ 1 := fun _ =>
    inv_le_one_of_one_le₀ (by exact_mod_cast F.hOneLeM7)
  have hUniformBound := hWeightSpec6 E (hWithinBounds4 cWeight (by omega)) F hM _ hUniformLeOne
  rw [F.combination_uniform_eq_mean] at hUniformBound
  obtain ⟨-, hPSpec, hWeightedNormBound⟩ := hUniformBound
  obtain ⟨-, hPointBound2⟩ := hP E (hWithinBounds4 cPower (by omega)) F hM
  have hu0 : (F.p ⊞₂ F.averageCopy).mean2 = 0 := by rw [Filtration2.degree_box, hp0, hPSpec, add_zero]
  have hpy := (hConstSpec2 E (hWithinBounds4 cPair (by omega)) F hM).1
  obtain ⟨tt, hDistinct⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have hOneLeTT : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, hDistinct]; exact one_le_pow₀ hOneLeZ
  have hMLe11 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  obtain ⟨hResult, hMatrixBound, hMatrixEstimate⟩ := hConstSpec E (hWithinBounds4 cMatrix (by omega)) F hMLe11 tt hOneLeTT hDistinct.le
  have hu1 : tt / (1 + tt) ≤ 1 := by rw [div_le_one (by positivity)]; exact le_add_self
  have hScaledRateOn : GaloisWeightFamily.On2 E.g F.m ((tt / (1 + tt)) • F.exceptionRateNNReal) := on_smul_of_le_one hRateOn hu1
  have hUS : ∀ τ j μ, ((tt / (1 + tt)) • F.exceptionRateNNReal) τ j μ ≤ F.s τ j μ := by
    intro τ j μ
    have h1 := (profile_pointwise_bounds F).2.1 τ j μ
    calc ((tt / (1 + tt)) • F.exceptionRateNNReal) τ j μ = (tt / (1 + tt)) * F.exceptionRateNNReal τ j μ := rfl
      _ ≤ 1 * F.exceptionRateNNReal τ j μ := mul_le_mul_of_nonneg_right hu1 zero_le
      _ = F.exceptionRateNNReal τ j μ := one_mul _
      _ ≤ F.s τ j μ := h1
  have hst := hSt E (hWithinBounds4 stableLevel (by omega)) F hM _ _ _ hScaledRateOn hMatrixBound hUS hMatrixEstimate hUniformLeOne
  rw [F.combination_uniform_eq_mean] at hst
  have hx : F.x' = E.S.nu2 (E.A • (F.p ⊞₂ F.averageCopy)) := rfl
  have h2 := hU E (hWithinBounds4 cThreshold3 (by omega)) F.cutAtSix (F.p ⊞₂ F.averageCopy) hPProp hu0 hPLast
  rw [← hx] at h2
  have hd : dist (E.S.reduce2 (F.p ⊞₂ F.averageCopy)) (E.S.reduce2 F.averageCopy) ≤ norm2 (E.S.reduce2 F.p) := by
    calc _ ≤ dist (F.p ⊞₂ F.averageCopy) F.averageCopy := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _
      _ = norm2 F.p := by rw [box_comm, dist_comm, dist_self_box]
      _ = _ := (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S _).symm
  have hBitStep := AdditiveCouplingBounds.norm_sq_add_gram_le_gram_reduce_box E.S F.p F.averageCopy
  have hWeightedNormLe : norm2 F.averageCopy ≤ E.Z ^ N := hWeightedNormBound.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  have hAuxNormLe : norm2 F.cutAtSix ≤ E.Z ^ N := hPLast.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  set MX := E.ℛ.evalOrZero ((tt / (1 + tt)) • F.exceptionRateNNReal) F.q F.X ⊞₂
    coneSum Finset.univ fun k => E.ℛ.evalOrZero (F.mixRows (tt / (1 + tt))) F.q₁ (F.coords3 k) with hMatchesTorsion
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ hOneLeZ
  have hOneLeW3 : (1 : ℝ) ≤ W := one_le_pow₀ hOneLeZ
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have hBetaPos5 : 0 ≤ E.g.β := E.g.betaPos.le
  have hk : norm2 (E.S.reduce2 F.p) ^ 2 - e ≤ pairing2 (E.S.reduce2 (F.p ⊞₂ F.averageCopy)) (E.S.reduce2 F.p) := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
    linarith
  have hα : pairing2 (E.S.reduce2 F.averageCopy) (E.S.reduce2 F.cutAtSix ⊞₂ tt • E.S.reduce2 F.p) ≤ (1 + tt) * e + D * e := by
    have h1 := AuxiliaryTheory.MetricCone.inner_sub_le_norm_mul_dist (E.S.reduce2 F.averageCopy) (E.S.reduce2 F.cutAtSix ⊞₂ tt • E.S.reduce2 F.p) ((1 + tt) • E.S.reduce2 MX)
    rw [inner_smul_right2] at h1
    have hNormLeD : norm2 (E.S.reduce2 F.averageCopy) ≤ D := by rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]; exact hWeightedNormLe
    have h3 := mul_le_mul hNormLeD hResult dist_nonneg (by positivity)
    have hst' : pairing2 (E.S.reduce2 F.averageCopy) (E.S.reduce2 MX) ≤ e := by rw [inner_comm]; exact hst
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := CopyFrameBounds.inner_le_of_near_maximizer (ξ := E.S.reduce2 (F.p ⊞₂ F.averageCopy)) (α := E.S.reduce2 F.averageCopy)
    (k := E.S.reduce2 F.p) (ζ := E.S.reduce2 F.cutAtSix) hOneLeTT he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [hDistinct, hOneLePow5] at hcone
  have hNormSqLe : norm2 (E.S.reduce2 F.cutAtSix) ^ 2 ≤ D ^ 2 := by
    rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
    exact pow_le_pow_left₀ (normOf_nonneg _) hAuxNormLe 2
  have hq : norm2 (E.S.reduce2 F.cutAtSix) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right hNormSqLe (by positivity)
  have hRewrittenBound := CopyFrameBounds.inv_combination_le_eight_inv hD1 hOneLeW3
  rw [← heq] at hRewrittenBound
  have hI : pairing2 (E.S.reduce2 F.cutAtSix) (E.S.reduce2 (F.p ⊞₂ F.averageCopy)) ≤ norm2 F.cutAtSix ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [inner_comm]
    linarith
  have hLowDigitSum2 := CopyFrameBounds.graded_piece_map_le E k
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hAI := mul_le_mul_of_nonneg_left hI ha0
  have hANonneg : 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ := by positivity
  have hBetaNonneg : 0 ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by positivity
  linarith

end ZetaTheory.ZeroDensityData2

end
