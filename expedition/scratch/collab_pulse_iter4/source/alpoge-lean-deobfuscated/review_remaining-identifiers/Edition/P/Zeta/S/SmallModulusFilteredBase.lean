/- Reading edition
Proves the existence of base constants such that scaled families attached to each
projective node are filtered shifted for every sufficiently large exponent constant.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FoldAndEncodingBoundedApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallModulusShift.FilteredBase

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_filtered_shift_base : ∃ C₀ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ) (C : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps → C₀ ≤ C →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → ∀ v : IntegralProjectivePoint,
      TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨8, 1, ?_⟩
  intro c hc w sc g _ ε Θ r κ m N _ ϖ i₀ kl logTwoSteps C hSizeAux hC 𝓔 hinj radius9 hAbsBound hLogBound2 R hR1 v
  have hΘ : (100 : ℝ) ≤ Θ := hSizeAux.theta_ge_hundred
  have hm1 : 1 ≤ m := hSizeAux.one_le_m3
  have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMLeTheta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hSizeAux.mLeR) hSizeAux.r_le
  have hKappaLeTheta : (κ : ℝ) ≤ Θ := hSizeAux.kappaLe
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [hSizeAux.varpiEq]
    have := g.betaPos
    positivity
  have hEightLeC : (8 : ℝ) ≤ C := by exact_mod_cast hC
  have hLogTLeTheta : Real.log sc.T ≤ Θ := by
    have hε0 : 0 < ε := hSizeAux.ε_pos
    have hEpsLeTenth : ε ≤ 1 / 10 := hSizeAux.epsBound
    have hOneLeCDivEps : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ hOneLeCDivEps
    have hTLePow2 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have hN := hSizeAux.alphaSizeBound
    have hTLeN : sc.T ≤ (N : ℝ) := by
      have : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) hp
      linarith
    exact (Real.log_le_log hTPos hTLeN).trans hSizeAux.logNLe
  set maxBound : ℝ := max radius9 1 with hMaxBound3
  have h1 : 1 ≤ maxBound := le_max_right _ _
  have hR' : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ maxBound := fun x α => (hAbsBound x α).trans (le_max_left _ _)
  set σ : ℝ := 2 * Θ ^ 2 with hSigmaEq6
  have hσ : 1 ≤ σ := by nlinarith
  have hKappaLogLeSigmaSq : (κ : ℝ) * (m + 1) * Real.log (3 * maxBound) ≤ σ ^ 2 := by
    have hLogMaxBoundLeThetaSq : Real.log maxBound ≤ Θ ^ 2 := by
      rcases le_total radius9 1 with h | h
      · rw [hMaxBound3, max_eq_right h, Real.log_one]; positivity
      · rw [hMaxBound3, max_eq_left h]; exact hLogBound2
    have hLogBound : Real.log (3 * maxBound) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hLogNonneg : 0 ≤ Real.log (3 * maxBound) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hKappaLeTheta (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * maxBound) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 hLogBound hLogNonneg (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have hThetaProductLe : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have hSqEq : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [hSigmaEq6]; ring
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr hTPos
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ : ℝ := (sc.T)⁻¹ / (4 * m) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hDeltaDef, div_le_one (by positivity)]; nlinarith
  have h := ZetaTheory.ImportedBelow.approx_bounded_of_encoding_bound (w := w) hinj h1 hR' v (nodeWeight v) hσ hKappaLogLeSigmaSq hδ hδ₁
  have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  have hFactorNonneg : (0 : ℝ) ≤ ((nodeWeight v : ℝ≥0) : ℝ) := (nodeWeight v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [hDeltaDef]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have hLogSigmaLeSubOne : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogFourMLe : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogFourMNonneg : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [hSigmaEq6] at hLogSigmaLeSubOne; nlinarith
  have hrange : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have hMulBound : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hLogNonneg2 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
    have hMBound : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul hMLeTheta hMulBound (by positivity) (by positivity)
    have hFactorScaledLogRatioLe : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul hFactorLeFour hMBound (by positivity) (by norm_num)
    have hEqPow : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [hSigmaEq6]; ring
    have hPowLe : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have hThetaPowLeRDivVarpi : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have hThetaEighthLePowC : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right hThetaEighthLePowC hϖ.le
      linarith
    linarith
  have hScaledMDeltaLeInvT : ((nodeWeight v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [hDeltaDef]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, IsBoundedBy.mono hu hrange, hd.trans hScaledMDeltaLeInvT⟩

end ZetaTheory.Filter.SmallModulusShift.FilteredBase
