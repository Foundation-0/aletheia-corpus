/- Reading edition
Shows that under the window-scale hypotheses there are constants C and c bounding the norm
of the projected modular family built from a window-indicator vanishing-weight family
evaluated on nondegenerate simplex data.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.W.WindowIndicatorFamilyProperties
public import P.Zeta.P.PartitionAndGatheredProfileNormBounds
public import P.Zeta.I.IndependentSumGram
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.ProjectedFamilyNorm

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_projected_family_norm_bound : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)],
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ X : SampleDomain → weightedSimplex 𝓔 N, Uniform2 X →
      norm2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y X) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨0, 5000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 Q _ hQ J X hX
  classical
  have hΘ : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hThetaPowLe : Θ ^ 5000 ≤ sc.T := hS.baseLe2
  have hTNonneg : 0 ≤ sc.T := le_trans (pow_nonneg (by linarith) _) hThetaPowLe
  have hRpowNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTNonneg _
  have hFourThetaLe : 4 * Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (4 * Θ ^ 4) ^ 1000 ≤ Θ ^ 5000 := by
      have e1 : (4 * Θ ^ 4) ^ 1000 = 4 ^ 1000 * Θ ^ 4000 := by ring
      have e2 : Θ ^ 5000 = Θ ^ 1000 * Θ ^ 4000 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) 1000) (by positivity)
    have h2 : (0 : ℝ) ≤ 4 * Θ ^ 4 := by positivity
    have h3 : ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ = 4 * Θ ^ 4 :=
      Real.pow_rpow_inv_natCast h2 (by norm_num)
    calc 4 * Θ ^ 4 = ((4 * Θ ^ 4) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ := h3.symm
      _ ≤ sc.T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) (h1.trans hThetaPowLe) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hm : (m : ℝ) ≤ r := by exact_mod_cast hS.mLeR
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) :=
      mul_le_mul hS.kappaLe (by linarith [hS.r_le]) (by positivity) (by linarith)
    have h2 : Θ ^ 2 * 2 ≤ Θ ^ 2 * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Θ)
    simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  have hLogCardLe : Real.log (Fintype.card (ResidueBox (κ := κ) Q)) ≤
      Fintype.card (CoordIndex2 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
    simp only [ResidueBox, Fintype.card_pi, ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α.2)))]
    calc ∑ α : CoordIndex2 κ m, Real.log (Q α.2 : ℝ) ≤ ∑ _α : CoordIndex2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQ α.2
      _ = Fintype.card (CoordIndex2 κ m) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hC : ∃ C : SampleDomain → ResidueBox (κ := κ) Q, Uniform2 (pair2 C X)
  · obtain ⟨C, hCX⟩ := hC
    have e := StructuralData.proj_Y_eq (TransferCertificate.reweight 1 Prod.fst
      (TransferCertificate.comap2 (fun p : ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N => shiftModVector 1 p.1 p.2) shiftModVector_balanced
        (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))) C X hCX
    unfold pushForward
    rw [e]
    have hB : Uniform2 fun o => shiftModVector (𝓔 := 𝓔) (N := N) 1 (C o) (X o) :=
      TransferCertificate.nondegenerate_comp_balanced shiftModVector_balanced (pair2 C X) hCX
    have hpi := WindowIndicatorFamilies.window_family_transfer_bound hE.prime_power_scale_of_bounds hS J _ hB
    have hCNondeg : Uniform2 C := (nondegenerate_pair_iff.1 hCX).1
    have hF := WeightedNormEstimates2.partition_norm_sq_le_log_card w.A.toEquivariantModel hCNondeg (Z := C) (fun _ _ h => h)
    have hNormLe : norm2 (partitionValue w.A.toEquivariantModel C) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
      have h1 : Real.log (Fintype.card (ResidueBox (κ := κ) Q)) ≤ (sc.T ^ (1 / 1000 : ℝ) / 2) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (hcard.trans (by linarith : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) / 2))
          (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
        nlinarith
      nlinarith [normOf_nonneg (partitionValue w.A.toEquivariantModel C)]
    have hNormContract : ∀ u : w.A.M.F, norm2 (stabilizerProj X u) ≤ norm2 u := by
      intro u
      have h := EquivariantPartitions.dist_proj_le2 (W := w.A.toEquivariantModel) X u 0
      rw [EventMeasure.stabilizer_proj_eq_of_fixed2 (TransferCertificate.zero_fixedByStabilizer2 X)] at h
      unfold norm2
      exact h
    refine (hNormContract _).trans ((PrimePowerApproximation.IndependentSums.norm_box_le_add _ _).trans ?_)
    rw [normOf_smul, NNReal.coe_one, one_mul]
    have hStackNormLe : norm2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => shiftModVector (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) ≤
        Θ ^ 4 := hpi
    show norm2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => shiftModVector (𝓔 := 𝓔) (N := N) 1 (C o) (X o)) +
      norm2 (partitionValue w.A.toEquivariantModel C) ≤ _
    linarith
  · unfold pushForward
    show norm2 (StructuralData.hProjNormSq _ X) ≤ _
    rw [StructuralData.hProjNormSq, dif_neg hC]
    simpa using hRpowNonneg

end ZetaTheory.Filter.ProjectedFamilyNorm

end
