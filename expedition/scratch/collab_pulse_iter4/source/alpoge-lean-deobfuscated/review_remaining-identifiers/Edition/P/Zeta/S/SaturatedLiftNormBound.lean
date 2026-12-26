/- Reading edition
Assuming band approximants exist, produces an exponent bound under which the norm of the
stacked family is at most the saturated lift norm plus a low digit error.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.S.ShearedFamilyNumericBound
public import P.Zeta.S.SaturatedTransferPartitionBounds
public import P.Zeta.C.ChartLiftDistance
public import P.Zeta.F.FilteredFamilyFromPathApprox
public import P.Zeta.P.ProfileEnergyBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.SaturatedLiftBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

private theorem sqrt_error_sum_le_inv2 {T M F t ε : ℝ} (hT : 2 ≤ T) (hε : ε = ((T ^ 20)⁻¹) ^ 2)
    (hMLeT3 : M ≤ T) (hF0 : 0 ≤ F) (hFLeT4 : F ≤ T) (ht : T ^ 40 ≤ t) :
    100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t) ≤ 1 / T := by
  have hTPos : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have hTwoPowLeTPow : (2 : ℝ) ^ 18 ≤ T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
  have hu : T ^ 2 * 2 ^ 18 ≤ T ^ 20 := by
    have : T ^ 20 = T ^ 2 * T ^ 18 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hTwoPowLeTPow (by positivity)
  have hu0 : 0 < T ^ 20 := by positivity
  set s : ℝ := (T ^ 20)⁻¹ with hsDef
  have hs0 : 0 < s := inv_pos.2 hu0
  have hSMulTPowEqOne : s * T ^ 20 = 1 := inv_mul_cancel₀ hu0.ne'
  have hu1 : 1 ≤ T ^ 20 := one_le_pow₀ hOneLeT5
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hu1
  have hSqLeTs : s ^ 2 ≤ T * s := by nlinarith
  have hScalarCondition : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1t : 1 / t ≤ s ^ 2 := by
    have hTPowEqSq : T ^ 40 = (T ^ 20) ^ 2 := by ring
    rw [hsDef, inv_pow, ← hTPowEqSq, one_div]
    exact inv_anti₀ (by positivity) ht
  have hOneDivTNonneg : 0 ≤ 1 / t := by positivity
  have hMFLeTSq : M * F ≤ T ^ 2 := by
    have := mul_le_mul hMLeT3 hFLeT4 hF0 (by linarith)
    nlinarith
  have hA : ε + 100 * M * F / t ≤ (11 * T * s) ^ 2 := by
    have e1 : 100 * M * F / t = 100 * (M * F) * (1 / t) := by ring
    have e2 : 100 * (M * F) * (1 / t) ≤ 100 * T ^ 2 * s ^ 2 := by
      have := mul_le_mul hMFLeTSq h1t hOneDivTNonneg (by positivity)
      nlinarith
    have hSSqLeTSqMulSSq : s ^ 2 ≤ T ^ 2 * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) (by nlinarith)
    rw [e1, hε]
    nlinarith [e2, hSSqLeTSqMulSSq]
  have hB : (ε + ε + 1 / t) * (F + 1) ≤ (3 * T * s) ^ 2 := by
    have e1 : ε + ε + 1 / t ≤ 3 * s ^ 2 := by rw [hε]; linarith
    have e2 : F + 1 ≤ 2 * T := by linarith
    have := mul_le_mul e1 e2 (by linarith) (by positivity)
    nlinarith
  have hA' : √(ε + 100 * M * F / t) ≤ 11 * T * s :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hB' : √((ε + ε + 1 / t) * (F + 1)) ≤ 3 * T * s :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have hfin : 1700 * T * s ≤ 1 / T := by
    rw [le_div_iff₀ hTPos]
    have : 1700 * T ^ 2 * s ≤ T ^ 20 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    nlinarith
  linarith [hε, hA', hB', hfin, h1t, hSqLeTs]

theorem exists_saturated_lift_norm_bound (hS : BandApproximantExists) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      IsAdmissibleZeta.LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo' hi' : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') → hi' ≤ 19 / 10 * lo' → lo' ≤ hi' →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ v, (|ν v| : ℝ) ≤ H) →
    ∀ (t : ℝ≥0), sc.T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ lo' → 4 * hi' ≤ k * t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (t : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      norm2 ((averagedStructuralData hν (s, 1) t R fun v => IsAdmissibleZeta.gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y Z) ≤
        norm2 ((averagedStructuralData hν (s, 1) t R fun v => IsAdmissibleZeta.shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
          fun o => liftAdd (B' o) (Z o)) + PrimePowerApproximation.lowDigitSum sc 4 := by
  obtain ⟨cB, hB⟩ := IsAdmissibleZeta.ShearedCellApprox.opposite_cell_gram_lower hS 40
  obtain ⟨cS, hSBound⟩ := IsAdmissibleZeta.saturated_gram_partitionElement_le hS 40
  obtain ⟨cR, hR⟩ := IsAdmissibleZeta.EnergyBounds.sheared_and_opposite_filtered hS 40
  refine ⟨cB + cS + cR + 40, ?_⟩
  intro c hc w sc g hGInput hG σ Pl Rest _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo' hi' hsupp hhi hIntervalAux J k ν hν hk
    hKBound15 hNuAbsLe2 t hHeightAux14 htLeLo hkBound7 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hIndepBPrimeFst
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.baseLeT
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTFortyLeTPowC : sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 (by omega)
  have hTPowLeT : sc.T ^ 40 ≤ (t : ℝ) := hTFortyLeTPowC.trans hHeightAux14
  have hOneLeCastT : (1 : ℝ) ≤ (t : ℝ) := (one_le_pow₀ hOneLeT5).trans hTPowLeT
  have hOneLeT : (1 : ℝ≥0) ≤ t := by exact_mod_cast hOneLeCastT
  have hScalarCondition : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos hOneLeT
  set ε : ℝ := (sc.T ^ 40)⁻¹ with hDeltaDef4
  have hε0 : 0 ≤ ε := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (t : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g hGInput hG e st m l L q₀ N Q H hC J (ν v) (hNuAbsLe2 v) _ hρ
  have hSBoundAtT := hSBound c (by omega) w sc g hGInput hG e st m l L q₀ N Q H hC lo' hi' hsupp hhi hIntervalAux J ν hν hk hKBound15 hNuAbsLe2 t
    hOneLeT htLeLo hkBound7 hΛ R hR1 hSqrtLe12 s hs hSLe5 B' Z hIndepBPrimeFst
  have h₀ : ∀ v, dist ((IsAdmissibleZeta.shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
      partitionValue w.A.toEquivariantModel B') ((IsAdmissibleZeta.gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y Z ⊞₂
      partitionValue w.A.toEquivariantModel B') ≤ ε := fun v =>
    hB c (by omega) w sc g hGInput hG e st m l L q₀ N Q H hC J (ν v) (hNuAbsLe2 v) B' Z hIndepBPrimeFst
  have hK := PrimePowerApproximation.chart_lift_dist_le (by omega : 0 < k) hν hs hScalarCondition (R := R)
    (fun v => IsAdmissibleZeta.shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v))
    (fun v => IsAdmissibleZeta.gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N)
    (fun V : Box Q × Box N => liftAdd V.1 V.2) IsAdmissibleZeta.shiftAdd_isBalanced (e₀ := ε)
    (e₁ := ε + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / t)
    (o := ε) hε0 hε0 (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) hIndepBPrimeFst h₀ hSBoundAtT
  have hPartitionEstimate := IsAdmissibleZeta.EnergyBounds.partition_norm_sq_eq_sum_log w B' Z hIndepBPrimeFst
  have hF0 : 0 ≤ norm2 (partitionValue w.A.toEquivariantModel B') := normOf_nonneg _
  have hsq : √(∑ α, Real.log (Q α)) = norm2 (partitionValue w.A.toEquivariantModel B') := by
    rw [← hPartitionEstimate, Real.sqrt_sq hF0]
  rw [hsq] at hK
  have hMLeT3 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumLogQLe : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have hFLeT4 : norm2 (partitionValue w.A.toEquivariantModel B') ≤ sc.T := by
    have h2 : norm2 (partitionValue w.A.toEquivariantModel B') ^ 2 ≤ sc.T ^ 2 := by
      rw [hPartitionEstimate]
      have := mul_le_mul_of_nonneg_right hMLeT3 (by linarith : (0 : ℝ) ≤ sc.T / 100)
      nlinarith
    exact (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h2
  have hEpsilonEstimate := sqrt_error_sum_le_inv2 (ε := ε) hTwoLeT (by rw [hDeltaDef4]; ring) hMLeT3 hF0 hFLeT4 hTPowLeT
  generalize (TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => IsAdmissibleZeta.gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y Z = indexedWittVariables
    at hK ⊢
  generalize (TransferCertificate.averagedStructuralData hν (s, 1) t R fun v => IsAdmissibleZeta.shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
    (fun o => liftAdd (B' o) (Z o)) = elemX at hK ⊢
  generalize partitionValue w.A.toEquivariantModel B' = shiftElem at hK hEpsilonEstimate
  have hNormLeNormAddDist : norm2 indexedWittVariables ≤ norm2 elemX + dist (elemX ⊞₂ shiftElem) (indexedWittVariables ⊞₂ shiftElem) := by
    have h1 : norm2 indexedWittVariables = dist shiftElem (indexedWittVariables ⊞₂ shiftElem) := by rw [AuxiliaryTheory.MetricCone.box_comm, AuxiliaryTheory.MetricCone.dist_self_box]
    have h2 : norm2 elemX = dist shiftElem (elemX ⊞₂ shiftElem) := by rw [AuxiliaryTheory.MetricCone.box_comm, AuxiliaryTheory.MetricCone.dist_self_box]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have hInvTLeScale : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.SaturatedLiftBound
