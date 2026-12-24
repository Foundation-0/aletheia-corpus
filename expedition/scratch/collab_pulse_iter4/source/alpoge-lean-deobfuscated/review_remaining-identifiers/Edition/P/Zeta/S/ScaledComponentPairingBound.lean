/- Reading edition
Under the cover hypothesis, lower bounds the pairing of one scaled component against the
full weighted combination by the corresponding single-block pairing minus small error.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.B.BusemannAlmostAdditivityBounds
public import P.Zeta.F.FixedPolarClosureAndTermIsolation
public import P.Zeta.C.CrossTermMomentAndNormBounds
public import P.Zeta.C.CrossTermTwoSidedGramBound
public import P.ZeroEstimates.G.GaussianTruncationLocalApproximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityData2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairing_ge_scaled_component (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (r : ℕ) (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → (∀ b, E.liftStable m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ (a : GaloisWeightFamily L) (k₁ : κ), E.SizeParams m a q →
      E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (E.A • E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁))) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (E.pairedProfileSum matrixBlock Θ s X blockPoints)) := by
  intro integerShift k
  obtain ⟨reductionParameter, cr, hr⟩ := busemann_nu_box_add_ge (L := L) (integerShift + 2) (k + 1)
  obtain ⟨orthogonalityParameter, co, ho⟩ := ZetaTheory.PairedSumDecoupling.CrossTermGram.trace_zero_on_real_span hH integerShift (reductionParameter + k + 3)
  obtain ⟨cs, hs⟩ := ZetaTheory.PairedSumDecoupling.CrossTermGram.shifted_partition_sum_norm_bound (L := L) integerShift
  obtain ⟨cm, hm⟩ := ZetaTheory.PairedSumDecoupling.move (L := L) integerShift
  refine ⟨orthogonalityParameter, max (max cr co) (max cs cm) + integerShift + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r Θ s hOn hRAux hSBound hSizeBound hCube hRatio hsA hBlockCondition a k₁ hMemAll
  have hM1 : cr ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : co ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : cs ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCmLeMax : cm ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hy0, hYAux, hu0, hUAux, hw0, hwn⟩ :=
    hs E (hE.mono (by omega)) matrixBlock m q q' X blockPoints hF Θ s hOn hsA a k₁ hMemAll
  obtain ⟨hGramAux, hGramZero⟩ :=
    ho E (hE.mono (by omega)) matrixBlock m q q' X blockPoints hF r Θ s hOn hRAux hSBound hSizeBound hCube hsA hBlockCondition a k₁ hMemAll
  have hMatrixEstimate := hm E (hE.mono (by omega)) matrixBlock m q q' X blockPoints hF Θ s hOn hRatio hsA hBlockCondition k₁
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hZne : E.Z ≠ 0 := hZPos.ne'
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hBetaNonneg : 0 ≤ E.g.β := le_trans (pow_nonneg hTPos.le _) E.width_params_exist.1.2.2.2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg hBetaNonneg hZPos.le)]
  have hGramEq8 : pairing2 (E.S.reduce2 (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁)))
        (E.S.reduce2 (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
          (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints)) -
      pairing2 (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁))
        (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
          (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) ≤ (E.Z ^ reductionParameter)⁻¹ :=
    hGramAux.trans (inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ (by omega)))
  have hReductionEstimate := hr E (hE.mono (by omega)) _ _ _ hy0 hu0 hw0 hYAux hUAux hwn hGramEq8
  have hlip := E.S.stageFactor.abs_pairing_sub_le_norm (E.ℛ.evalOrZero a q (X k₁))
    (ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero E.S.stageFactor (E.pairedProfileSum matrixBlock Θ s X blockPoints))
    (ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero E.S.stageFactor (E.A • (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁) ⊞₂
          (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
            (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints))))
  have hdist := (ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.center_dist_le E.S.stageFactor _ _).trans hMatrixEstimate
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left hYAux (by norm_num : (0 : ℝ) ≤ 2)) hdist dist_nonneg
    (by positivity)
  have hAMulGramBound := mul_le_mul_of_nonneg_left hGramZero E.A.coe_nonneg
  rw [mul_neg] at hAMulGramBound
  have hInvZLeInvHundred : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) E.hundred_le
  have hInvPowNonneg : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hZPos.le _)
  have hBetaInvZPowSuccBound : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    rw [pow_succ, mul_inv]
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (100 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInvZLeInvHundred hInvPowNonneg) hBetaNonneg
      _ = E.g.β * (E.Z ^ k)⁻¹ / 100 := by ring
  have hZMulInvPowSucc : E.Z * (E.Z ^ (k + 1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [pow_succ E.Z (k + 1), mul_inv, mul_left_comm, mul_inv_cancel₀ hZne, mul_one]
  have hAInvZPowBound : (E.A : ℝ) * (E.Z ^ (reductionParameter + k + 3))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    calc (E.A : ℝ) * (E.Z ^ (reductionParameter + k + 3))⁻¹ ≤ (E.A : ℝ) * (E.Z ^ (k + 1 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ (by omega)))
            E.A.coe_nonneg
      _ = E.g.β * (E.Z * (E.Z ^ (k + 1 + 1))⁻¹) := by rw [hA]; ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [hZMulInvPowSucc]
      _ ≤ _ := hBetaInvZPowSuccBound
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.tPowInvPos.le (sq_nonneg _)
  have hZT : E.Z ^ (integerShift + 2) * E.Z * E.Z ^ k ≤ E.sc.T := by
    calc E.Z ^ (integerShift + 2) * E.Z * E.Z ^ k = E.Z ^ (integerShift + k + 3) := by ring
      _ ≤ E.Z ^ (max (max cr co) (max cs cm) + integerShift + k + 10) := pow_le_pow_right₀ hOneLeZ (by omega)
      _ ≤ E.sc.T := hE.2.1
  have hInvTPowLeInvTTenth : (E.sc.T ^ E.depth6)⁻¹ ≤ (E.sc.T ^ 10)⁻¹ :=
    inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT (by have := hE.1; omega))
  have hTCubeMulInvTTenth : E.sc.T ^ 3 * (E.sc.T ^ 10)⁻¹ = (E.sc.T ^ 7)⁻¹ := by
    rw [show E.sc.T ^ 10 = E.sc.T ^ 3 * E.sc.T ^ 7 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hTPos.ne'), one_mul]
  have hTCubeMulELeInvTSeventh : E.sc.T ^ 3 * E.sc.e ≤ (E.sc.T ^ 7)⁻¹ := by
    rw [← hTCubeMulInvTTenth]
    exact mul_le_mul_of_nonneg_left (E.width_params_exist.1.1.1.trans hInvTPowLeInvTTenth) (pow_nonneg hTPos.le _)
  have h7 : (E.sc.T ^ 7)⁻¹ ≤ (100 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans E.sc.hundred_le_T (le_self_pow₀ hOneLeT (by norm_num)))
  have hScaledErrorLeHalf : 6 * E.Z ^ (integerShift + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k ≤ (2 : ℝ)⁻¹ := by
    calc 6 * E.Z ^ (integerShift + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k =
          6 * (E.Z ^ (integerShift + 2) * E.Z * E.Z ^ k) * (E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ 6 * E.sc.T * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZT (by norm_num)) he0
      _ = 6 * (E.sc.T ^ 3 * E.sc.e) := by ring
      _ ≤ 6 * (100 : ℝ)⁻¹ := by linarith
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hX : 6 * E.Z ^ (integerShift + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := by
    calc 6 * E.Z ^ (integerShift + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) =
          6 * E.Z ^ (integerShift + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k * (E.Z ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ (pow_ne_zero _ hZne) _).symm
      _ ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right hScaledErrorLeHalf hInvPowNonneg
  have hScaledErrorLeHalfBetaInv : 2 * E.Z ^ (integerShift + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    calc 2 * E.Z ^ (integerShift + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) =
          E.g.β * (6 * E.Z ^ (integerShift + 2) * E.Z * (E.sc.e * E.sc.T ^ 2)) := by rw [hA]; ring
      _ ≤ E.g.β * ((2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹) := mul_le_mul_of_nonneg_left hX hBetaNonneg
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have hPairingWithSum : E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (E.A • (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁) ⊞₂
          (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
            (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints)))) -
      2 * E.Z ^ (integerShift + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (E.pairedProfileSum matrixBlock Θ s X blockPoints)) := by
    have h1 := (abs_le.mp hlip).1
    have h2 := hL
    linarith
  have hPairingDifference : E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (E.A • E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁))) -
      (E.A : ℝ) * (E.Z ^ (reductionParameter + k + 3))⁻¹ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
      E.S.b (E.ℛ.evalOrZero a q (X k₁)) (E.S.nu2 (E.A • (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁) ⊞₂
          (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
            (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints)))) := by
    linarith
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hBetaNonneg hInvPowNonneg
  linarith

end ZetaTheory.ZeroDensityData2

end
