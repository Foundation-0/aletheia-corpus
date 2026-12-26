/- Reading edition
Shows that summing disjointly supported scheme profiles over a block stays bounded by m,
and states a quantitative estimate comparing combined gathered outputs with shifted
partitions under a band hypothesis.
-/

module
public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.D.DisjointSupportLevelSets
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.B.BusemannAlmostAdditivityBounds
public import P.Zeta.P.PartitionWeightedGramUpperBound
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.Zeta.C.CombinedOutputSizeBounds
public import P.ZeroEstimates.G.GaussianTruncationLocalApproximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.BlockPairingEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem fibreDepthSum_le_of_disjoint {ι κ : Type} [Fintype κ] [DecidableEq ι] (matrixBlock : κ → ι) (f : κ → DepthProfile L) (m : ℕ)
    (hf : ∀ k τ j, f k τ j ≤ m)
    (hd : ∀ k k', k ≠ k' → matrixBlock k = matrixBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (b : ι) (τ) (j) :
    ZeroDensityData2.fibreDepthSum matrixBlock f b τ j ≤ m := by
  unfold ZeroDensityData2.fibreDepthSum
  by_cases h : ∃ k₀ ∈ Finset.univ.filter (fun k => matrixBlock k = b), f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, hKZeroProp⟩ := h
    rw [Finset.sum_eq_single_of_mem k₀ hk₀ (fun k hk hKNeKZero => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk₀
      exact hd k₀ k (Ne.symm hKNeKZero) (hk₀.trans hk.symm) τ j hKZeroProp)]
    exact hf k₀ τ j
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem model_integral_le_pow (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (r : ℕ) (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → (∀ b, E.liftStable m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → DepthProfile L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → matrixBlock k = matrixBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints)
            (E.S.nu2 (E.pairedProfileSum matrixBlock Θ s X blockPoints)) ≤
          ∑ b, (E.A : ℝ) * totalWeightSum m (Θ b) + s * E.entropyBudget κ q + E.g.β * (E.Z ^ k)⁻¹ := by
  intro integerShift k
  obtain ⟨c₁, h₁⟩ := ZetaTheory.FibreGatherEstimates.grid_box_weighted_degree_le hH integerShift (k + integerShift + 5)
  obtain ⟨cu, hu⟩ := busemann_nu_le_gram_reduce (L := L) (integerShift + 2) (k + 2)
  obtain ⟨km, cm, hm⟩ := gram_le_mass_add_scaled_log_card (L := L) integerShift (k + 3)
  obtain ⟨cs, hCs⟩ := ZetaTheory.BlockPairingEstimates.ScaledLogSizeBounds2.shifted_sum_zero_moment_and_norm_le (L := L) integerShift
  refine ⟨km, max (max c₁ cu) (max cm cs), ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r Θ s bigS hLocal hS hS' hr hΘ hsA hβ f hf hd
  have hECOne := hE.mono (le_trans (le_max_left c₁ cu) (le_max_left _ _))
  have hECu := hE.mono (le_trans (le_max_right c₁ cu) (le_max_left _ _))
  have hECm := hE.mono (le_trans (le_max_left cm cs) (le_max_right _ _))
  have hECs := hE.mono (le_trans (le_max_right cm cs) (le_max_right _ _))
  have hZeroBound := (ZetaTheory.PairedSumDecoupling.coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF).1
  obtain ⟨hm1, hFSecond, -, hFFourth, -, hFSixth, -, -, hFNinth, -, -, hFLast⟩ := id hF
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg hBetaPos.le hZPos.le)]
  have hAPos : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := hBetaPos.le.trans hβ
  set s' : ℝ≥0 := (s / E.A).toNNReal with hSEq2
  have hSPrimeLeOne : s' ≤ 1 := by
    rw [hSEq2, Real.toNNReal_le_one]
    exact (div_le_one hAPos).2 hsA
  have hScale15 : (E.A : ℝ) * (s' : ℝ) = s := by
    rw [hSEq2, Real.coe_toNNReal _ (div_nonneg hs0 hAPos.le)]
    field_simp
  have hmn : m ≤ E.sc.n := by exact_mod_cast hFSecond.trans E.hZLeNPrime
  have hFProp := fibreDepthSum_le_of_disjoint matrixBlock f m hf hd
  obtain ⟨hFirst, hSecond, hu0, hUAux⟩ := hCs E hECs matrixBlock m q q' X blockPoints hF Θ s' bigS hSPrimeLeOne f hFProp
  have hU : E.pairedProfileSum matrixBlock Θ s X blockPoints = E.A • (E.combinedOutput Θ (fun _ => q') blockPoints ⊞₂ s' • E.shiftedPartition2 matrixBlock X blockPoints) := by
    have hc : E.A * s' = s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, hScale15, Real.coe_toNNReal _ hs0]
    rw [ZeroDensityData2.pairedProfileSum, ZeroDensityData2.combinedOutput, MetricCone.smul_box, ZeroEstimates.smul_box_sum, smul_smul, hc]
  rw [hU]
  set Y := coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints with hYDef
  set Y' := E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints with hYPrimeDef
  set u' := E.combinedOutput Θ (fun _ => q') blockPoints ⊞₂ s' • E.shiftedPartition2 matrixBlock X blockPoints with hUPrime3
  have hM : dist Y Y' ≤ (E.Z ^ (k + integerShift + 5))⁻¹ := h₁ E hECOne matrixBlock m q q' X blockPoints hF f hf hd
  have hlip := E.S.stageFactor.abs_pairing_sub_le_dist Y Y' (ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero E.S.stageFactor (E.A • u'))
  have hBDiffLe : E.S.b Y (E.S.nu2 (E.A • u')) - E.S.b Y' (E.S.nu2 (E.A • u')) ≤
      2 * dist Y Y' * dist (E.S.nu2 (E.A • u')) ImportedChain.o := (abs_le.mp hlip).2
  have hSmulCompZero : (E.A • u').mean2 = 0 := by
    rw [Filtration2.degree_smul, hu0, mul_zero]
  have hno : dist (E.S.nu2 (E.A • u')) ImportedChain.o = E.A * norm2 u' := by
    have h := E.S.stageFactor.dist_center_origin (E.A • u')
    rw [centered_of_first_moment_zero hSmulCompZero, MetricCone.normOf_smul] at h
    exact h
  have hBYPrimeLe : E.S.b Y' (E.S.nu2 (E.A • u')) ≤ E.A * pairing2 (E.S.reduce2 Y') (E.S.reduce2 u') + E.g.β * (E.Z ^ (k + 2))⁻¹ :=
    hu E hECu Y' u' hFirst hu0 hSecond
  have hΓ : Real.log (Fintype.card (κ → ResidueVector E.w.D q)) = E.entropyBudget κ q := by
    rw [ZeroDensityData2.entropyBudget, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hSizeLevel : ∀ b, E.SizeParams m (E.weightLevelSet (ZeroDensityData2.fibreDepthSum matrixBlock f b)) q' := fun b =>
    size_params_of_level_bound (E := E) (ZeroDensityData2.fibreDepthSum matrixBlock f b) (hFProp b) hm1 hmn hFSecond hFNinth
  have hSizeTheta : ∀ b, E.SizeParams m (Θ b) q' := fun b => ⟨hm1, hmn, hFSecond, bigS b, hFNinth⟩
  have hLogCard3 : Real.log (Fintype.card (κ → ResidueVector E.w.D q)) ≤ E.Z ^ integerShift := by rw [hΓ]; exact hFSixth
  have hmono : pairing2 (E.S.reduce2 Y') (E.S.reduce2 u') ≤
      ∑ b, totalWeightSum m (Θ b) + (s' : ℝ) * E.entropyBudget κ q + (E.Z ^ (k + 3))⁻¹ := by
    rw [← hΓ]
    exact hm E hECm m r (fun b => E.weightLevelSet (ZeroDensityData2.fibreDepthSum matrixBlock f b)) Θ (fun _ => q') blockPoints
      (fun o k => E.shiftByLift matrixBlock X blockPoints k o) s' hFFourth hr hLogCard3 hSPrimeLeOne hSizeLevel hSizeTheta hLocal (fun _ => hS')
      (fun _ => hFLast) hZeroBound
  have hInvPowNonneg : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hZPos.le _)
  have hZne : E.Z ≠ 0 := hZPos.ne'
  have e1 : E.Z ^ (integerShift + 2) * E.Z * (E.Z ^ (k + integerShift + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + integerShift + 5 = (k + 2) + (integerShift + 2) + 1 by ring, pow_add, pow_add, pow_one]
    field_simp <;> ring
  have e2 : E.Z * (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    field_simp <;> ring
  have hFourInvLe : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.hundred_le]
    rw [pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ hInvPowNonneg
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hZ2
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hDistNuLe : dist (E.S.nu2 (E.A • u')) ImportedChain.o ≤ E.A * E.Z ^ (integerShift + 2) := by
    rw [hno]
    exact mul_le_mul_of_nonneg_left hUAux hAPos.le
  have hCrossTermLe : 2 * dist Y Y' * dist (E.S.nu2 (E.A • u')) ImportedChain.o ≤ 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have h := mul_le_mul hM hDistNuLe dist_nonneg (inv_nonneg.2 (pow_nonneg hZPos.le _))
    have h' : (E.Z ^ (k + integerShift + 5))⁻¹ * (E.A * E.Z ^ (integerShift + 2)) = E.g.β * (E.Z ^ (k + 2))⁻¹ := by
      rw [hA, ← e1]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans h'.le) (by norm_num)
  have hGramLe3 : (E.A : ℝ) * pairing2 (E.S.reduce2 Y') (E.S.reduce2 u') ≤
      ∑ b, (E.A : ℝ) * totalWeightSum m (Θ b) + s * E.entropyBudget κ q + E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    calc (E.A : ℝ) * pairing2 (E.S.reduce2 Y') (E.S.reduce2 u') ≤
          (E.A : ℝ) * (∑ b, totalWeightSum m (Θ b) + (s' : ℝ) * E.entropyBudget κ q + (E.Z ^ (k + 3))⁻¹) :=
          mul_le_mul_of_nonneg_left hmono hAPos.le
      _ = ∑ b, (E.A : ℝ) * totalWeightSum m (Θ b) + ((E.A : ℝ) * (s' : ℝ)) * E.entropyBudget κ q +
          E.g.β * (E.Z * (E.Z ^ (k + 3))⁻¹) := by
          rw [mul_add, mul_add, Finset.mul_sum, hA]
          ring
      _ = _ := by rw [hScale15, e2]
  have h4 : 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) = E.g.β * (4 * (E.Z ^ (k + 2))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hFourInvLe hBetaPos.le
  linarith [hBDiffLe, hCrossTermLe, hBYPrimeLe, hGramLe3, h4]

end ZetaTheory.BlockPairingEstimates

end
