/- Reading edition
Proves elementary numeric bounds and combines them to bound squared distances of
opposite-cell approximants by self-energy minus mass drop plus explicit error terms.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.S.ShearedFamilyNumericBound
public import P.Zeta.S.SaturatedTransferPartitionBounds
public import P.Zeta.C.ChartLiftDistance
public import P.Zeta.P.PairedShearLiftNormBound
public import P.Zeta.F.FilteredFamilyFromPathApprox
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.Zeta.S.SquaredApproximationErrorBounds
public import P.Zeta.P.ProfileEnergyBounds
public import P.Zeta.P.PerturbedNormSquareBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

namespace EnergyBound

theorem energy_numeric_aux_bounds {M P m Θ T F ε y2 s2 : ℝ} (hSizeNonneg3 : 0 ≤ M) (hP : P ≤ M) (hm0 : 0 ≤ m)
    (hT : 2 ≤ T) (hMLeT3 : M ≤ T) (hkAux4 : ε ≤ 1) (hF0 : 0 ≤ F) (hsq : s2 ≤ M * m)
    (hy2 : y2 ≤ s2 + P * m + ε) (hFSqLeMTheta : F ^ 2 ≤ M * Θ) (hFLeT3 : F ^ 2 ≤ M * (T / 100))
    (hCardCases : M = 0 ∨ (1 ≤ M ∧ m * 0.69 + 1 ≤ Θ ∧ m * 0.69 + 1 ≤ T / 100)) :
    1 ≤ M ^ 2 * Θ + 1 ∧ M * F ≤ M ^ 2 * Θ + 1 ∧ F + 1 ≤ 2 * (M ^ 2 * Θ + 1) ∧ F ≤ T ∧
      y2 ≤ 4 * (M ^ 2 * Θ + 1) ∧ y2 ≤ T ^ 2 := by
  have hTPos4 : 0 ≤ T := by linarith
  have hTPowLe11 : 4 ≤ T ^ 2 := by nlinarith
  have hPmLeMm : P * m ≤ M * m := mul_le_mul_of_nonneg_right hP hm0
  have hMmNonneg : 0 ≤ M * m := mul_nonneg hSizeNonneg3 hm0
  rcases hCardCases with hM | ⟨hM1, hWeightSpec, hTm⟩
  · subst hM
    have hFSqNonpos : F ^ 2 ≤ 0 := by simpa using hFSqLeMTheta
    have hFZero3 : F = 0 := by nlinarith [sq_nonneg F]
    subst hFZero3
    refine ⟨by simp, by simp, by norm_num, hTPos4, ?_, ?_⟩
    · simp at hsq hPmLeMm; linarith
    · simp at hsq hPmLeMm; linarith
  · have hOneLeTheta : 1 ≤ Θ := by linarith [mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 0.69)]
    have hThetaNonneg11 : 0 ≤ Θ := by linarith
    have hOneLeMTheta : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM1 hOneLeTheta
    have hMLeSq : M ≤ M * M := le_mul_of_one_le_left hSizeNonneg3 hM1
    have hMThetaLeMSqTheta : M * Θ ≤ M ^  2 * Θ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right hMLeSq hThetaNonneg11
    have hMThetaNonneg : 0 ≤ M * Θ := by linarith
    have hFLeMTheta : F ≤ M * Θ := by
      have h2 : F ^ 2 ≤ (M *    Θ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hF0 hMThetaNonneg two_ne_zero).1 h2
    have hFLeT : F ≤ T := by
      have h2 : F ^ 2 ≤ T ^     2 := by
        have := mul_le_mul_of_nonneg_right hMLeT3 (by linarith : (0 : ℝ) ≤ T / 100)
        nlinarith
      exact (pow_le_pow_iff_left₀ hF0 hTPos4 two_ne_zero).1 h2
    have hMFLe : M * F ≤ M ^ 2 * Θ := by
      calc M * F ≤ M * (M *     Θ) := mul_le_mul_of_nonneg_left hFLeMTheta hSizeNonneg3
        _ = M ^ 2 * Θ := by     ring
    have hScaledMmLeMTheta : M * (m * 0.69) ≤ M * Θ := mul_le_mul_of_nonneg_left (by linarith) hSizeNonneg3
    have hMmLeTm : M * m ≤ T *  m := mul_le_mul_of_nonneg_right hMLeT3 hm0
    have hTmBound : T * (m * 0.69) ≤ T * (T / 100) := mul_le_mul_of_nonneg_left (by linarith) hTPos4
    refine ⟨by linarith, by     linarith, by linarith, hFLeT, ?_, ?_⟩
    · nlinarith
    · nlinarith

end EnergyBound

private theorem levelData_mono_exponent {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hT : (100 : ℝ) ≤ sc.T)
    (hOneLeBetaT6 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl Rest σ : Type} [Fintype σ] {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : LevelInductionData c' sc g e st m l L q₀ N Q H) :
    LevelInductionData c sc g e st m l L q₀ N Q H := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTPowLe : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT hcc
  have hBetaTPowLe : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaT6 hcc
  refine { h with alphaSizeBound := fun α => ?_, alphaProductBound := fun α => ?_, alphaBound2 := fun α => ?_, piBound := fun π => ?_ }
  · have h1 := h.alphaSizeBound α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.alphaProductBound α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.alphaBound2 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.piBound π
    have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_of_totalRadius_pos
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

set_option maxHeartbeats 800000 in
theorem oppositeCell_dist_sq_le (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, TransferCertificate.admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ Z : SampleDomain → Box N, Uniform2 Z →
      norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y Z) ^ 2 ≤
        totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
          2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
          c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) + (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cB, hB⟩ := ShearedCellApprox.opposite_cell_gram_lower hS (2 * c₁ + 60)
  obtain ⟨cS, hSBound⟩ := saturated_gram_partitionElement_le hS (2 * c₁ + 60)
  obtain ⟨cN, hN⟩ := EnergyBounds.shear_lift_norm_sq_bound hS (2 * c₁ + 60)
  obtain ⟨cR, hR⟩ := EnergyBounds.sheared_and_opposite_filtered hS (2 * c₁ + 60)
  refine ⟨cB + cS + cN + cR + 4000000 * (cN + 1) + 2 * cN + 160000 + 4000000, ?_⟩
  intro c hc w sc g hBalance hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hLoLe J k ν hν hk hKLeT
    hNuAbsLe2 σ' hσ1 hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 Θ hΘ Z hDataZ
  obtain ⟨B', hBPrimeSpec⟩ := EnergyBounds.exists_nondegenerate_pair_left Q Z hDataZ
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.baseLeT
  have hOneLeSigmaPrimeReal : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ1
  have hSigmaPrimePos : (0 : ℝ≥0) < σ' := lt_of_lt_of_le one_pos hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := le_trans hOneLeSigmaPrimeReal hSigmaLeLo
  have hε0 : 0 ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hkAux4 : (sc.T ^ (2 * c₁ + 60))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨hsq, hSqAux, hPl, hPlAux⟩ := EnergyBounds.level_data_energy_bounds (by omega : 1 ≤ c) hC hsupp hOneLeLo hhi
  have h₀ : ∀ v, dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
      partitionValue w.A.toEquivariantModel B') ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y Z ⊞₂
      partitionValue w.A.toEquivariantModel B') ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := fun v =>
    hB c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hC J (ν v) (hNuAbsLe2 v) B' Z hBPrimeSpec
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (σ' : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (σ' : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hC J (ν v) (hNuAbsLe2 v) _ hρ
  have hSigmaPrimeBound := hSBound c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hC lo hi hsupp hhi hLoLe J ν hν hk hKLeT hNuAbsLe2 σ'
    hσ1 hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hBPrimeSpec
  have hK := PrimePowerApproximation.chart_lift_dist_le (by omega : 0 < k) hν hs hSigmaPrimePos (R := R)
    (fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v))
    (fun v => gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N)
    (fun V : Box Q × Box N => liftAdd V.1 V.2) shiftAdd_isBalanced (e₀ := (sc.T ^ (2 * c₁ + 60))⁻¹)
    (e₁ := (sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ')
    (o := (sc.T ^ (2 * c₁ + 60))⁻¹) hε0 hε0
    (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) hBPrimeSpec h₀ hSigmaPrimeBound
  have hSumLogEqNormSq := EnergyBounds.partition_norm_sq_eq_sum_log w B' Z hBPrimeSpec
  set F : ℝ := √(∑ α, Real.log (Q α)) with hFEq5
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hPartitionNormEqF : norm2 (partitionValue w.A.toEquivariantModel B') = F := by
    rw [hFEq5, ← hSumLogEqNormSq, Real.sqrt_sq (normOf_nonneg _)]
  have hK' : dist ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
        (fun o => liftAdd (B' o) (Z o)) ⊞₂ partitionValue w.A.toEquivariantModel B')
      ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y Z ⊞₂
        partitionValue w.A.toEquivariantModel B') ≤
      100 * ((sc.T ^ (2 * c₁ + 60))⁻¹ + √((sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * F / σ') +
        √(((sc.T ^ (2 * c₁ + 60))⁻¹ + (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') * (F + 1)) +
        (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') := by
    have hK2 := hK
    rw [hPartitionNormEqF] at hK2
    exact hK2
  have hCNLeC : cN ≤ c := by omega
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hBalance.2.2.2.1
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T :=
    one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ hOneLeT2) hβ) hOneLeT2
  have hYNonneg : (0 : ℝ) ≤ sc.Y := by
    have h1 := hBalance.2.2.2.2.1
    have h2 := sc.lo_le_Y
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := pow_nonneg (by linarith) _
    linarith
  have hBetaTPowLeG : (g.β * sc.T) ^ cN ≤ sc.G := le_trans (pow_le_pow_right₀ hOneLeBetaT hCNLeC) hG
  have hSigmaGTPowLeLambda : ((σ' : ℝ) * sc.G * sc.T) ^ cN ≤ sc.ω.Λ := by
    have hOneLeG : (1 : ℝ) ≤ sc.G := le_trans (one_le_pow₀ hOneLeBetaT) hG
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeSigmaPrimeReal hOneLeG) hOneLeT2
    exact le_trans (pow_le_pow_right₀ h1 hCNLeC) hΛ
  obtain ⟨hy1, hy2⟩ := hN cN le_rfl w sc g (ZeroEstimates.ScaleConditions2.mono hCNLeC hBalance) hBetaTPowLeG e st m l L q₀ N Q H
    (levelData_mono_exponent hCNLeC hHundredLeT hOneLeBetaT hYNonneg hC) lo hi hsupp hhi hLoLe J ν hν hk hKLeT hNuAbsLe2 σ'
    hσ1 hSigmaLeLo hHiLe4 hSigmaGTPowLeLambda R hR1 hSqrtLe12 s hs hSLe5 B' Z hBPrimeSpec
  generalize hX : (TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y Z = indexedWittVariables
    at hK' ⊢
  generalize hY : (TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
    (fun o => liftAdd (B' o) (Z o)) = firstPoint2 at hK' hy1 hy2
  generalize hShiftEq10 : partitionValue w.A.toEquivariantModel B' = shiftPoint at hK'
  have hNormLeNormAddDist : norm2 indexedWittVariables ≤ norm2 firstPoint2 + dist (firstPoint2 ⊞₂ shiftPoint) (indexedWittVariables ⊞₂ shiftPoint) := by
    have h1 : norm2 indexedWittVariables = dist shiftPoint (indexedWittVariables ⊞₂ shiftPoint) := by rw [box_comm, dist_self_box]
    have h2 : norm2 firstPoint2 = dist shiftPoint (firstPoint2 ⊞₂ shiftPoint) := by rw [box_comm, dist_self_box]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have hMLeT3 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumLogQLeCardTheta : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hΘ α
      _ = Fintype.card σ * Θ := by simp
  have hSumLogQLe : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have hLogTwoGt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hFSqEqLogSum : F ^ 2 = ∑ α, Real.log (Q α) := by rw [← hPartitionNormEqF]; exact hSumLogEqNormSq
  have hCardCases : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ (m : ℝ) * 0.69 + 1 ≤ Θ ∧
      (m : ℝ) * 0.69 + 1 ≤ sc.T / 100) := by
    rcases isEmpty_or_nonempty σ with hSigmaEmpty | ⟨⟨α₀⟩⟩
    · left
      have := hSigmaEmpty
      simp
    · right
      have hScaledMLeMLogTwo : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hLogTwoGt.le hm0
      exact ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, by linarith [(hPlAux α₀).trans (hΘ α₀)],
        by linarith [(hPlAux α₀).trans (hC.hLogQLe6 α₀)]⟩
  obtain ⟨E, hEDef⟩ : ∃ E : ℝ, E = (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / (σ' : ℝ) :=
    ⟨_, rfl⟩
  rw [← hEDef] at hy1 hy2
  have hENonneg : 0 ≤ E := by rw [hEDef]; positivity
  have hOneLeSqrtSigmaPrime : 1 ≤ √(σ' : ℝ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(σ' : ℝ) := Real.sqrt_le_sqrt hOneLeSigmaPrimeReal
  have hSqrtSigmaLe : √(σ' : ℝ) ≤ σ' := by
    have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ σ')
    calc √(σ' : ℝ) = √(σ' : ℝ) * 1 := (mul_one _).symm
      _ ≤ √(σ' : ℝ) * √(σ' : ℝ) := mul_le_mul_of_nonneg_left hOneLeSqrtSigmaPrime (Real.sqrt_nonneg _)
      _ = σ' := h
  have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hC.depth
  have hP0 : 0 ≤ 2 * (Fintype.card Pl : ℝ) * (hi ^ 2 * Real.log 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))
  have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hmn hP0]
  have hCLower : ((4000000 * (cN + 1) + 2 * cN + 160000 : ℕ) : ℝ) ≤ c := by
    exact_mod_cast (by omega : 4000000 * (cN + 1) + 2 * cN + 160000 ≤ c)
  push_cast at hCLower
  have hCNNonneg : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
  rcases hCardCases with hSizeNonneg3 | ⟨hM1, hWeightSpec, hTm⟩
  · have hFSqNonpos : F ^ 2 ≤ 0 := by rw [hFSqEqLogSum]; rw [hSizeNonneg3] at hSumLogQLeCardTheta; linarith
    have hFZero3 : F = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hFSqNonpos (sq_nonneg F))
    have hCardPlZero : (Fintype.card Pl : ℝ) = 0 := le_antisymm (hPl.trans hSizeNonneg3.le) (Nat.cast_nonneg _)
    have hTermNonpos : totalSelfEnergy sc.n st ≤ 0 := by rw [hSizeNonneg3] at hsq; linarith
    have hRatioNonneg : 0 ≤ 2 * levelMassDrop e sc.n st / (k * σ') := div_nonneg (by linarith) (by positivity)
    have hELeCNDivSqrtSigma : E ≤ cN / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * ((m   : ℝ) + 1) + 1 = 1 := by ring
      rw [hEDef, hSizeNonneg3, h0, mul_one]
      exact div_le_div_of_nonneg_left hCNNonneg (by linarith) hSqrtSigmaLe
    have hMomentEstimate : totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 0 := by
      have hz : 2 * (Fintype.card   Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 = 0 := by
        rw [hCardPlZero]; ring
      rw [hz, add_zero, sub_nonpos]
      exact hTermNonpos.trans hRatioNonneg
    have hfin := SquaredApproximationBounds.sq_le_of_approx_zero_sizes    (x := norm2 indexedWittVariables) (y := norm2 firstPoint2) (E := E)
      (P₀ := totalSelfEnergy sc.n st - 2 *  levelMassDrop e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)
      (M := Fintype.card σ) (F :=   F) (t := σ') (T := sc.T)
      (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      hTwoLeT le_rfl rfl hOneLeSigmaPrimeReal (normOf_nonneg _) (normOf_nonneg _) hSizeNonneg3 hFZero3 hMomentEstimate hENonneg
      (by linarith [hy1]) (by linarith [hNormLeNormAddDist, hK'])
    have h2 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) ≤ c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * Θ     + 1 = 1 := by ring
      rw [hSizeNonneg3, h0, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) = 2 * (cN / √(σ' : ℝ)) + 160000 / √(σ' : ℝ) := by ring
    linarith [hfin, h1, hELeCNDivSqrtSigma, h2, h3]
  · obtain ⟨α₀⟩ : Nonempty σ :=
      Fintype.card_pos_iff.1 (by exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card σ))
    have hN1 : (1 : ℝ) ≤ N α₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α₀))
    have hTPos4 : (0 : ℝ) < sc.T := by linarith
    have hTPowLeQ : sc.T ^ c ≤ (Q α₀ : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg hTPos4.le _) hN1) (hC.alphaProductBound α₀)
    have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hTwoLeT
    have hCLogTLeLogQ : (c : ℝ) * Real.log sc.T ≤ Real.log (Q α₀) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hTPos4 _) hTPowLeQ
    have hCLeTDivSixtyNine : (c : ℝ) ≤ sc.T / 69 := by
      have h1 := hC.hLogQLe6 α₀
      have h2 : (c : ℝ) * 0.69 ≤ (c : ℝ) * Real.log sc.T :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have hCNLeTDivSixtyNine : (cN : ℝ) ≤ sc.T / 69 := le_trans (by exact_mod_cast hCNLeC) hCLeTDivSixtyNine
    have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have hmSuccLeT : (m : ℝ) + 1 ≤ sc.T := by linarith
    have hThetaNonneg11 : 0 ≤ Θ := by linarith
    have hCardSqThetaAddOneNonneg : 0 ≤ (Fintype.card σ : ℝ) ^ 2 * Θ + 1 := by
      have := mul_nonneg (sq_nonneg (Fintype.card σ : ℝ)) hThetaNonneg11
      linarith
    have hCardSqSuccLeDouble : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ 2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Fintype.card σ : ℝ))
      linarith
    have hELeScaledDivSqrtSigma : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      rw [hEDef]
      calc (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / σ'
          ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / σ' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hCardSqSuccLeDouble hCNNonneg
        _ ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg hCNNonneg (by linarith)) (by linarith) hSqrtSigmaLe
        _ = 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    have hELeScaledTheta : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      hELeScaledDivSqrtSigma.trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) hCNNonneg) hCardSqThetaAddOneNonneg) hOneLeSqrtSigmaPrime)
    obtain ⟨hA1, hMFLe, hYBound, hFLeT3, hyA, hyT⟩ := EnergyBound.energy_numeric_aux_bounds (y2 := norm2 firstPoint2 ^ 2 - E) hCardSigmaNonneg hPl hm0
      hTwoLeT hMLeT3 hkAux4 hF0 hsq (by linarith [hy2]) (hFSqEqLogSum ▸ hSumLogQLeCardTheta) (hFSqEqLogSum ▸ hSumLogQLe) (Or.inr ⟨hM1, hWeightSpec, hTm⟩)
    have hELeTFourthDivTwentyThree : E ≤ sc.T ^ 4 / 23 := by
      have hMLeSq : (Fintype.card σ : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hCardSigmaNonneg hMLeT3 2
      have hCardSqSuccLeTCubeAddOne : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ sc.T ^ 2 * sc.T + 1 := by
        have := mul_le_mul hMLeSq hmSuccLeT (by positivity) (by positivity)
        linarith
      have hELeNumerator : E ≤ (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) := by
        rw [hEDef]; exact div_le_self (by positivity) hOneLeSigmaPrimeReal
      have h5 := mul_le_mul hCNLeTDivSixtyNine hCardSqSuccLeTCubeAddOne (by positivity) (by linarith)
      have hTPowLe11 : sc.T ^ 1 ≤ sc.T ^ 4 := pow_le_pow_right₀ hOneLeT2 (by norm_num)
      rw [pow_one] at hTPowLe11
      linarith [pow_nonneg hTPos4.le 4]
    have hNormLeTSq : norm2 firstPoint2 ≤ sc.T ^ 2 := by
      have hFourLeTSq : (4 : ℝ) ≤ sc.T ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) hTwoLeT 2
      have hMulTSqLe := mul_le_mul_of_nonneg_right hFourLeTSq (sq_nonneg sc.T)
      have h4 : norm2 firstPoint2 ^ 2 ≤ (sc.T ^ 2) ^ 2 := by linarith [hyT, hELeTFourthDivTwentyThree]
      exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 h4
    have hK1 : (1 : ℝ) ≤ (cN : ℝ) + 1 := by linarith
    have hThetaTermLeScaled : (Fintype.card σ : ℝ) ^ 2 * Θ + 1 ≤ ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      le_mul_of_one_le_left hCardSqThetaAddOneNonneg hK1
    have hfin := SquaredApproximationBounds.sq_le_of_approx_with_size_bound (x := norm2 indexedWittVariables) (y := norm2 firstPoint2)
      (P₀ := totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + E)
      (A := ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) (F := F) (M := Fintype.card σ)
      (t := σ') (T := sc.T) (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      hTwoLeT le_rfl rfl hOneLeSigmaPrimeReal hCardSigmaNonneg hF0 (normOf_nonneg _) (normOf_nonneg _) (by linarith) (by linarith) (by linarith) hFLeT3
      (by linarith [hy1]) (by linarith [hyA, hELeScaledTheta, mul_nonneg hCNNonneg hCardSqThetaAddOneNonneg]) hNormLeTSq (by linarith [hNormLeNormAddDist, hK'])
    have h2 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) ≤
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_right (show 4000000 * ((cN : ℝ) + 1) + 2 * cN ≤ c by linarith) hCardSqThetaAddOneNonneg
      linarith
    have h3 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) =
        4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    linarith [hfin, h1, hELeScaledDivSqrtSigma, h2, h3]

end ZetaTheory.IsAdmissibleZeta
