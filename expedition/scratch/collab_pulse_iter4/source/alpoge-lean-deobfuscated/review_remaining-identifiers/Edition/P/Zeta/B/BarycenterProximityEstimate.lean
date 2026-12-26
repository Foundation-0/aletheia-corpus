/- Reading edition
Combines a Lipschitz bound for the pairing functional, a truncation norm bound and
elementary square-root comparisons to show the configuration's constructed barycenter is
close to the reference point and has vanishing volume.
-/

module

public import P.Zeta.C.CopyAverageConcentration
public import P.Zeta.P.ProjectionInnerProductEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.B.BarycenterStabilityForPlaceFunctionals
public import P.Zeta.S.ScaledCenterAndBarycenterEstimates
public import P.Zeta.C.CopyFrameProfileAdmissibility
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Barycenter

theorem abs_pairing_sub_le_of_volume_zero {E : ZeroDensityData2 L} (y : E.w.W.M.F) {n n' : E.S.X} (hn : E.S.volume3 n = 0) (hn' : E.S.volume3 n' = 0) :
    |E.S.b y n - E.S.b y n'| ≤ norm2 y * dist n n' := by
  have hz : ((0 : ℝ≥0) • y) = 0 := by
    have h := normOf_smul (0 : ℝ≥0) y
    rw [NNReal.coe_zero, zero_mul] at h
    have h' : dist ((0 : ℝ≥0) • y) 0 = 0 := h
    exact dist_eq_zero.1 h'
  have hb : ∀ m : E.S.X, E.S.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have h := E.S.stageFactor.busemann_smul_shift (0 : ℝ≥0) 0 y m
    rw [Filtration2.translate_zero, NNReal.coe_zero, zero_mul] at h
    exact h
  have h := (E.S.stageFactor.center_properties y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  have h2 : dist y.center2 ((0 : ℝ≥0) • y).center2 ≤ norm2 y := by
    refine (Filtration2.dist_truncation_le E.S.stageFactor.mass_eq_one _ _).trans (le_of_eq ?_)
    rw [hz]; rfl
  calc |E.S.b y n - E.S.b y n'|
        = |(E.S.b y n - E.S.b ((0 : ℝ≥0) • y) n) - (E.S.b y n' - E.S.b ((0 : ℝ≥0) • y) n')| := by
          rw [hb n, hb n', sub_zero, sub_zero]
    _ ≤ dist y.center2 ((0 : ℝ≥0) • y).center2 * dist n n' := h
    _ ≤ norm2 y * dist n n' := mul_le_mul_of_nonneg_right h2 dist_nonneg

theorem norm_truncation_le {E : ZeroDensityData2 L} (w : E.w.W.M.F) : norm2 w.center2 ≤ norm2 w := by
  have h2 := Filtration2.normOf_truncation_sq (by rw [FiniteRankModel.lattice_unitDim_eq]; exact E.w.W.mass) w
  have h3 := normOf_nonneg w.center2
  have h4 := normOf_nonneg w
  nlinarith [sq_nonneg w.mean2]

theorem inv_pow_le_inv_pow_of_le {Z : ℝ} (hDataZ : 1 ≤ Z) {a b : ℕ} (h : a ≤ b) : (Z ^ b)⁻¹ ≤ (Z ^ a)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hDataZ h)

theorem le_of_sq_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

open CopyFrame in
theorem dist_barycenter_le_and_volume_zero (hH : Quantitative2.BandApproximantExists L) : ∀ κ K : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (F.M : ℝ) ≤ E.Z ^ κ → dist F.imageBarycenter F.x' ≤ E.g.β * (E.Z ^ K)⁻¹ ∧ E.S.volume3 F.imageBarycenter = 0 := by
  intro κ K
  obtain ⟨constBase, h5⟩ := amplitude_width_le_pairing_diff hH κ (2 * K + 3)
  obtain ⟨hPowerLower, hDepthExpLower⟩ := sum_copy_b_le hH (κ + 2) (2 * K + 3)
  obtain ⟨lowerConst, h7⟩ := dist_copy_mean_sq_le hH κ (2 * K + 3)
  obtain ⟨cEight, hAuxBound⟩ := norm_mean_sq_le hH κ (2 * K + 3)
  obtain ⟨growthThreshold, hGrowth⟩ := CopyFrameGathering.copy_frame_size_params (L := L)
  obtain ⟨stageConst, hStageGain⟩ := norm_gather_sq_le (L := L)
  obtain ⟨constStage, hEleven⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨constBase + hPowerLower + lowerConst + cEight + growthThreshold + stageConst + constStage, fun E hE F hMEstimate => ?_⟩
  have hO : ∀ c', c' ≤ constBase + hPowerLower + lowerConst + cEight + growthThreshold + stageConst + constStage → E.withinBounds c' := fun c' h => hE.mono h
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := hZPos.ne'
  have hZPowPos : ∀ n : ℕ, 0 < E.Z ^ n := fun n => pow_pos hZPos n
  have hβ : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos hβ hZPos).le
  have hMOne : (1 : ℝ) ≤ F.M := by exact_mod_cast F.hOneLeM7
  have hMLeZPow : (F.M : ℝ) ≤ E.Z ^ (κ + 2) := hMEstimate.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  obtain ⟨hX, hXs, -⟩ := (nondegenerate_pair_iff (E := F.X) (E' := fun ω k => F.coords3 k ω)).1 F.exists_uniform_multiplier_of_lifts
  obtain ⟨hXsMem, -⟩ := (nondegenerate_family_iff (E := F.coords3)).1 hXs
  obtain ⟨-, -, lie_statement_of_inputs, hGrowthAux6, hFrobSpec⟩ := hGrowth E (hO growthThreshold (by omega)) F
  have hNormX : norm2 (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) ≤ E.Z :=
    le_of_sq_bound (normOf_nonneg _) hZPos.le (hStageGain E (hO stageConst (by omega)) F.m F.q F.exceptionRateNNReal F.X lie_statement_of_inputs hX)
  have hDistSqLeZSq : F.evalNorm ^ 2 ≤ E.Z ^ 2 := hStageGain E (hO stageConst (by omega)) F.m F.q F.c F.X hFrobSpec hX
  have hsS : norm2 (coneSum Finset.univ fun j => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) ≤ E.Z ^ (κ + 1) :=
    hEleven E (hO constStage (by omega)) (ν := Fin F.M) F.m (fun _ => F.s) (fun _ => F.q₁) F.coords3
      (by simpa using hMEstimate) (fun _ => hGrowthAux6) hXsMem
  have hδ : 0 < (E.Z ^ (2 * K + 3))⁻¹ := inv_pos.2 (hZPowPos _)
  have hδ1 : (E.Z ^ (2 * K + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
  have hρ : F.varianceTerm ≤ F.evalNorm ^ 2 := by
    have h0 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    show F.evalNorm ^ 2 * (1 - (F.M : ℝ)⁻¹) ≤ F.evalNorm ^ 2
    nlinarith [mul_nonneg (sq_nonneg F.evalNorm) h0]
  have hDistSqBound2 : ∀ j, dist (F.gatheredCopy j) F.averageCopy ^ 2 ≤ F.varianceTerm + (E.Z ^ (2 * K + 3))⁻¹ :=
    fun j => h7 E (hO lowerConst (by omega)) F hMEstimate j
  have hc : ∀ j, dist (F.gatheredCopy j) F.averageCopy ≤ Real.sqrt (F.varianceTerm + (E.Z ^ (2 * K + 3))⁻¹) :=
    fun j => (le_abs_self _).trans (Real.abs_le_sqrt (hDistSqBound2 j))
  have hNormCentral : norm2 F.averageCopy ^ 2 ≤ F.evalNorm ^ 2 / F.M + (E.Z ^ (2 * K + 3))⁻¹ := hAuxBound E (hO cEight (by omega)) F hMEstimate
  have hDivLe : F.evalNorm ^ 2 / F.M ≤ E.Z ^ 2 := (div_le_self (sq_nonneg _) hMOne).trans hDistSqLeZSq
  have hNormLeZAddOne : norm2 F.averageCopy ≤ E.Z + 1 := le_of_sq_bound (normOf_nonneg _) (by linarith) (by nlinarith)
  have hDistLeZAddOne : ∀ j, dist (F.gatheredCopy j) F.averageCopy ≤ E.Z + 1 := fun j =>
    le_of_sq_bound dist_nonneg (by linarith) (by nlinarith [hDistSqBound2 j])
  have hxo : ∀ j, dist (F.embeddedCopyPoint j) ImportedChain.o ≤ E.A * E.Z ^ (κ + 2) := fun j => by
    have hb1 : norm2 (F.p ⊞₂ F.gatheredCopy j) ≤ norm2 F.p + norm2 (F.gatheredCopy j) := by
      have h := dist_box_eq_of_compatible F.p (F.gatheredCopy j) 0 0
      rw [box_zero] at h
      exact h
    have hp : norm2 F.p ≤ norm2 (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) + norm2 (coneSum Finset.univ fun j => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) := by
      have h := dist_box_eq_of_compatible (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) (coneSum Finset.univ fun j => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) 0 0
      rw [box_zero] at h
      exact h
    have hNormTriangle : norm2 (F.gatheredCopy j) ≤ dist (F.gatheredCopy j) F.averageCopy + norm2 F.averageCopy := dist_triangle _ _ _
    have hZLeZPowSucc : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ hOneLeZ (by omega)
    have hpow2 : E.Z ^ (κ + 2) = E.Z * E.Z ^ (κ + 1) := by ring
    have hw : norm2 (F.p ⊞₂ F.gatheredCopy j) ≤ E.Z ^ (κ + 2) := by
      rw [hpow2]
      nlinarith [hDistLeZAddOne j, mul_le_mul_of_nonneg_right hDataZ (hZPowPos (κ + 1)).le]
    calc dist (F.embeddedCopyPoint j) ImportedChain.o = norm2 (E.A • (F.p ⊞₂ F.gatheredCopy j)).center2 :=
          E.S.stageFactor.dist_center_origin (E.A • (F.p ⊞₂ F.gatheredCopy j))
      _ = E.A * norm2 (F.p ⊞₂ F.gatheredCopy j).center2 := by rw [Filtration2.truncation_smul, normOf_smul]
      _ ≤ E.A * norm2 (F.p ⊞₂ F.gatheredCopy j) := mul_le_mul_of_nonneg_left (norm_truncation_le _) E.A.2
      _ ≤ E.A * E.Z ^ (κ + 2) := mul_le_mul_of_nonneg_left hw E.A.2
  haveI : Nonempty E.S.stageFactor.T.toMeasuredLattice.X := ⟨E.S.nu2 0⟩
  have hR : 0 ≤ (E.A : ℝ) * E.Z ^ (κ + 2) := mul_nonneg E.A.2 (hZPowPos _).le
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.hOneLeM7⟩, Finset.mem_univ _⟩
  have hxK : ∀ j, F.embeddedCopyPoint j ∈ {n ∈ E.S.stageFactor.B | E.S.stageFactor.volume3 n = 0} ∩
      Metric.closedBall ImportedChain.o ((E.A : ℝ) * E.Z ^ (κ + 2)) :=
    fun j => ⟨⟨E.S.stageFactor.center_mem _, scaled_center_volume_zero _⟩, Metric.mem_closedBall.2 (hxo j)⟩
  have hKc := E.S.stageFactor.volume_level_set_convex.inter2 (Local2.BarycenterBounds.closed_convex_set_closed_ball ImportedChain.o hR)
    ⟨F.embeddedCopyPoint ⟨0, F.hOneLeM7⟩, hxK _⟩
  have hSumBound := Local2.BarycenterBounds.firstMoment_mem_of_closedConvex hKc hs (fun j _ => hxK j)
  have hFrobVolume : E.S.volume3 F.imageBarycenter = 0 := hSumBound.1.2
  have hFrobDist : dist F.imageBarycenter ImportedChain.o ≤ E.A * E.Z ^ (κ + 2) := Metric.mem_closedBall.1 hSumBound.2
  have hFrobBound2 := hDepthExpLower E (hO hPowerLower (by omega)) F hMLeZPow F.imageBarycenter hFrobVolume hFrobDist
  have hSumDiff : ∑ j, (E.S.b (F.gatheredCopy j) F.imageBarycenter - E.S.b F.averageCopy F.imageBarycenter) ≤
      (F.M : ℝ) * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, F.busemann_average_eq F.imageBarycenter,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hBetaDeltaNonneg : 0 ≤ E.g.β * (E.Z ^ (2 * K + 3))⁻¹ := (mul_pos hβ hδ).le
    nlinarith [mul_le_mul_of_nonneg_right hMOne hBetaDeltaNonneg]
  have hEachBound : ∀ j, (E.A : ℝ) * F.varianceTerm - E.g.β * (E.Z ^ (2 * K + 3))⁻¹ ≤
      E.S.b (F.gatheredCopy j) (F.embeddedCopyPoint j) - E.S.b F.averageCopy (F.embeddedCopyPoint j) := fun j => h5 E (hO constBase (by omega)) F hMEstimate j
  have hFinal := F.barycenter_dist_sq_le hδ (mul_pos hβ hδ).le hc hSumDiff hEachBound
  have hW : (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 = ((E.Z ^ K)⁻¹) ^ 2 := by
    rw [show 2 * K + 3 = K * 2 + 3 by ring, pow_add, pow_mul]
    field_simp
  have hCubeBound : 3 * E.Z ^ 2 + 4 * E.Z ≤ E.Z ^ 3 := by nlinarith
  refine ⟨le_of_sq_bound dist_nonneg (mul_pos hβ (inv_pos.2 (hZPowPos K))).le (hFinal.trans ?_), hFrobVolume⟩
  calc 3 * (E.A : ℝ) ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ + 4 * E.A * (E.g.β * (E.Z ^ (2 * K + 3))⁻¹)
        = E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * (3 * E.Z ^ 2 + 4 * E.Z) := by rw [hA]; ring
    _ ≤ E.g.β ^ 2 * (E.Z ^ (2 * K + 3))⁻¹ * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left hCubeBound (mul_nonneg (sq_nonneg _) hδ.le)
    _ = (E.g.β * (E.Z ^ K)⁻¹) ^ 2 := by rw [mul_assoc, hW]; ring

end Barycenter

end ZetaTheory.ZeroDensityData2

end
