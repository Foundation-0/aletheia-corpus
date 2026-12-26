/- Reading edition
Proves that for every auxiliary modulus there is a radius such that scaled local families
at each node satisfy the filtered shifted condition.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FoldAndEncodingBoundedApproximation
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallModulusShift.LocalRadius

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_local_filtered_radius : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ) (C : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ (N₁ : ℕ) [NeZero N₁], ∃ R₀ : ℕ, ∀ v : IntegralProjectivePoint,
      TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (StructuralData.scaledPartitionFamily (w := w) (Γ := CoordIndex2 κ m → ZMod N₁) (m : ℝ≥0))) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨0, ?_⟩
  intro c _ w sc g _ ε Θ r κ m N _ ϖ i₀ kl logTwoSteps C hC N₁ _
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [hC.varpiEq]
    have := g.betaPos
    positivity
  set L : ℝ := Real.log (Fintype.card (CoordIndex2 κ m → ZMod N₁)) with hLDef
  have hLNonneg : 0 ≤ L := Real.log_natCast_nonneg _
  set σ : ℝ := 1 + L with hSigmaEq6
  have hσ : 1 ≤ σ := by linarith
  have hLLeSigmaSq : L ≤ σ ^ 2 := by nlinarith
  set δ : ℝ := (sc.T)⁻¹ / (4 * ((m : ℝ) + 1)) with hDeltaDef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hDeltaDef, div_le_one (by positivity)]
    have : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hLogFactorNonneg : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
    have : 0 ≤ Real.log (σ / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    positivity
  refine ⟨⌈(ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))))⌉₊, fun v => ?_⟩
  have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  intro X hX
  obtain ⟨y, hy, hYApprox, -⟩ := exists_rat_near_partition w.additionLawsExistIff (Z := X) hX.1 hσ hδ hδ₁ ((entropy_le_log_card hX.1).trans hLLeSigmaSq)
  refine ⟨nodeWeight v • ((m : ℝ≥0) • y), ?_, ?_⟩
  · have h1 := (hy.range.smul (m : ℝ≥0)).smul (nodeWeight v)
    refine IsBoundedBy.mono h1 ?_
    rw [NNReal.coe_natCast, le_div_iff₀ hϖ]
    have hc := Nat.le_ceil ((ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))))
    have hScaledLogFactorNonneg : 0 ≤ (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) := mul_nonneg hm0 hLogFactorNonneg
    calc ((nodeWeight v : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ
        ≤ 4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactorLeFour hScaledLogFactorNonneg) hϖ.le
      _ = (ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))) := by ring
      _ ≤ _ := hc
  · show dist (nodeWeight v • ((m : ℝ≥0) • y)) (nodeWeight v • ((m : ℝ≥0) • partitionValue w.A.toEquivariantModel X)) ≤ (sc.T)⁻¹
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul]
    have hScaledDistLe : ((m : ℝ≥0) : ℝ) * dist y (partitionValue w.A.toEquivariantModel X) ≤ (m : ℝ) * δ := by
      rw [NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hYApprox hm0
    have hMDelta : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
      rw [hDeltaDef, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
      nlinarith
    calc ((nodeWeight v : ℝ≥0) : ℝ) * (((m : ℝ≥0) : ℝ) * dist y (partitionValue w.A.toEquivariantModel X))
        ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul hFactorLeFour (hScaledDistLe.trans hMDelta) (by positivity) (by norm_num)
      _ = (sc.T)⁻¹ := by ring

end ZetaTheory.Filter.SmallModulusShift.LocalRadius
