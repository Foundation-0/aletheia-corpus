/- Reading edition
Defines a polynomial error budget in the scale parameters and, assuming band approximants,
bounds distances of node fibers by t times small terms plus a normalized square root of
that budget.
-/

module

public import P.Zeta.S.StageModulusExistence
public import P.Zeta.O.OppositeCellTruncationData
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.C.ConsecutiveShiftsAndGridBounds
public import P.Zeta.E.ExactLevelEnergyBound
public import P.Zeta.S.ShearedStackOppositeCellApproximation
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.C.ControlledApproximationStability
public import P.ZeroEstimates.V.VanishingWeightsWithWiderScale

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

def errorBudget2 (c : ℕ) (Θ : ℝ) (M k' : ℕ) (h ϖ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  Θ ^ c * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / T)

theorem exists_cone_distance_bound (hS : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] [Nonempty σ]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε : ℝ} (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) ≤ z) → z ≤ Θ → (m : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    ∀ (s : HasLocalProductExpansion w sc h η (scaledIndicatorWeights A f) q D R o ε),
    ∀ X₀ : SampleDomain → Box q, Uniform2 X₀ →
      ∃ D' : LocalModels.Data2 w.A.M ⌊sc.T ^ (1 / 100 : ℝ)⌋₊,
        (∀ v, D'.IsAdapted ((ν v : ℚ), (1 : ℚ))) ∧
        (∀ (ℓ : Nat.Primes) (p : ℕ), ∑ u : ZMod ℓ, ZeroEstimates.filtrationDefect ℓ D'.supportFiltration u p ≤
          errorBudget2 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ∧
        ∀ v, dist (t • (e.transformedFamily2 (ν v) s.y).Y X₀)
            (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.supportFiltration.eval2 ((ν v : ℚ), (1 : ℚ))) ≤
          t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
            Real.sqrt (errorBudget2 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) /
              ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
  obtain ⟨cx, hcx⟩ := exists_opposite_cell_data hS
  obtain ⟨ce, hce⟩ := IsAdmissibleZeta.exact hS
  obtain ⟨cn, hCn⟩ := ShearedStackApproximation.sheared_stack_approx_opposite_cell hS
  obtain ⟨cs, hcs⟩ := exists_moduli_for_stage (cx + ce + cn + 1)
  refine ⟨5 * (cx + ce + cn + 1) + 2 + cs, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t D R o ε hH hE htc hSup
    hfl hlo hU hUT hqz hEAux9 hmLeTheta hApproxAux s X₀ hXZero2
  set c' := cx + ce + cn + 1 with hc'
  have hTLower : (10 : ℝ) ^ 5000 ≤ sc.T := hH.prime_power_scale_of_bounds.1
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTLower
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hTGeOne
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hTGeOne
  have hOneLeH : 1 ≤ h := le_trans hOneLeTPow hE.threshold_le_half
  have hh : 0 < h := lt_of_lt_of_le one_pos hOneLeH
  have hOneLeTCast : (1 : ℝ) ≤ (t : ℝ) := le_trans hOneLeTPow htc
  have hOneLeT : (1 : ℝ≥0) ≤ t := by exact_mod_cast hOneLeTCast
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hTGeOne
  have hLogTLower : (5000 : ℝ) * Real.log 10 ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T := Real.log_le_log (by positivity) hTLower
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have hTPowLower : (10 : ℝ) ^ 50 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hTLower (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2 ▸ h1
  have hThreeLeG : 3 ≤ sc.G := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) (le_trans hTLower sc.threshold_le_half)
  clear hTLower
  have hTwelveLe2 : 12 ≤ Θ := by
    have hOneLeLogTen : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have := hE.log_square_le_of_size
    linarith
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    have h3 := hH.kLowerBound
    have hFirstNodeBounds := hH.nodes ⟨0, by omega⟩
    exact le_trans (by exact_mod_cast hFirstNodeBounds.1) hFirstNodeBounds.2
  have hCsLogTLeCLogT : (cs : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cs ≤ c)) hLogTNonneg
  have hLogQLower : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cs * Real.log sc.T ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hU' : ∀ α, 20 * Θ + cs * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hU α]
  obtain ⟨g, Q, hQ, hβ, hη, hBalance, hG, hCS, hQb, hBound⟩ :=
    hcs hH (ScaleBounds7.mono (by omega) hE) hSup hLogQLower hlo hU' hUT hOneLeHn
  haveI := hQ
  let witnesses : ∀ α, w.VanishingWeights sc (Q α) (boundedStepFamily h η (scaledIndicatorWeights A f) α) := fun α => (hBound α).some
  set k' := ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ with hk'
  have hThreeLeKPrime : 3 ≤ k' := Nat.le_floor (by push_cast; exact le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hTPowLower)
  have hkPrimeLe : (k' : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hkk' : (k : ℝ) ≤ k' := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
    exact_mod_cast Nat.le_floor (hH.hKLe11.trans h1)
  have hKPrimePos : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hsupp : ∀ α j μ, boundedStepFamily h η (scaledIndicatorWeights A f) α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
    intro α j μ hNonzero
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ hNonzero
    rw [Finset.mem_Ico] at hi
    have hb := StageShiftBounds.grid_value_between_beta_and_multiple (g := g) (K := k₁) (by rw [hη]; exact hH.ratio)
      (by simpa using hi.2) hμ
    rw [hβ] at hb
    exact hb
  have hJNonneg : (0 : ℝ) ≤ J := by linarith [hH.lowerBound7]
  have hJCondition : IsAdmissibleZeta.scaleGap e q 1 J := fun π => by
    have h1 := hH.pairRatioLowerBound π
    have h2 : (1 : ℝ) * J * q (e.lo π) ≤ Hn * J * q (e.lo π) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOneLeHn hJNonneg) (Nat.cast_nonneg _)
    linarith
  have hLogHnLe : Real.log Hn ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) hApproxAux
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have hLogQLePrime : ∀ α, Real.log (Q α) ≤ 12 * Θ := fun α => by
    have := (hQb α).2.2 z hqz
    linarith
  have hMLeTwelveTheta : (m : ℝ) ≤ 12 * Θ := by linarith
  have hNLogY : sc.n * Real.log sc.Y ≤ 12 * Θ := by linarith [hE.secondUpperBound]
  have hLogSumLe2 : Real.log (Hn + k') ≤ 12 * Θ := by
    have hT' : (1 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hTPowLower
    have hle : Hn + k' ≤ (2 * Hn) * sc.T ^ (1 / 100 : ℝ) := by
      have h1 := Nat.floor_le (a := sc.T ^ (1 / 100 : ℝ)) (by positivity)
      have h2 : Hn ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_right (by linarith) hT'
      have h3 : sc.T ^ (1 / 100 : ℝ) ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_left (by positivity) hOneLeHn
      have h4 : (2 * Hn) * sc.T ^ (1 / 100 : ℝ) = Hn * sc.T ^ (1 / 100 : ℝ) + Hn * sc.T ^ (1 / 100 : ℝ) := by ring
      rw [h4]
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hTPos] at h1
    have := hE.log_square_le_of_size
    linarith
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have hLogBetaTUpper : Real.log (g.β * sc.T) ≤ 12 * Θ := by
    have hAlphaBound := hCS.alphaBound2 α₀
    have hOneLeYPowN : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [(ZeroEstimates.InfiniteDepthScaling.seven_le_scale_y sc).1])
    have hb1 : 1 ≤ g.β * sc.T := by rw [hβ]; exact one_le_mul_of_one_le_of_one_le hOneLeH hTGeOne
    have h2 : (g.β * sc.T) ^ c' ≤ Q α₀ :=
      le_trans (le_mul_of_one_le_left (by positivity) hOneLeYPowN) hAlphaBound
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have hLogBetaTNonneg : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hb1
    have h3 : Real.log (g.β * sc.T) ≤ (c' : ℝ) * Real.log (g.β * sc.T) :=
      le_mul_of_one_le_left hLogBetaTNonneg (by exact_mod_cast (by omega : 1 ≤ c'))
    linarith [hLogQLePrime α₀]
  have hNodesNeZeroOne : ∀ u : Fin k', StageShiftBounds.consecutiveShift Hn u ≠ 0 ∧ StageShiftBounds.consecutiveShift Hn u ≠ 1 :=
    fun u => by
      have := StageShiftBounds.two_le_consecutive_shift hOneLeHn u
      omega
  have hFourLe5 : 4 * (19 / 10 * h) ≤ (k' : ℝ) * t := by
    have h1 := hH.hScaleBound32
    rw [hH.logBalancedWordCount_eq_sum] at h1
    have h2 : (k : ℝ) * t ≤ k' * t := mul_le_mul_of_nonneg_right hkk' (by positivity)
    linarith
  have hOneLeG : 1 ≤ sc.G := le_trans hTGeOne sc.threshold_le_half
  have hΛ : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
    have hOneLeHT3 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hTGeOne
    have hHLeG : h ≤ sc.G :=
      le_trans (le_trans (le_mul_of_one_le_right hh.le hTGeOne) (le_self_pow₀ hOneLeHT3 (by omega))) hE.scaleCondition
    have hTLeG2 : (t : ℝ) ≤ sc.G := le_trans hH.heightBound7 hHLeG
    have h3 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 3 := by
      have := sc.threshold_le_half
      calc (t : ℝ) * sc.G * sc.T ≤ sc.G * sc.G * sc.G := by gcongr
        _ = sc.G ^ 3 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ c' ≤ (sc.G ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h3 c'
      _ = sc.G ^ (3 * c') := by rw [← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hOneLeG (by omega)
      _ ≤ sc.ω.Λ := hE.lambdaLower2
  set Rx : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hRescale
  have hR1 : (t : ℝ) * sc.G ^ 5 + 2 ≤ Rx := by
    rw [hRescale]
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have hRxLeGPowSeven : (Rx : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * sc.G ^ 5)
    have hTLeG2 : (t : ℝ) ≤ sc.G := by
      have hOneLeHT3 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hTGeOne
      exact le_trans hH.heightBound7 (le_trans (le_trans (le_mul_of_one_le_right hh.le hTGeOne)
        (le_self_pow₀ hOneLeHT3 (by omega))) hE.scaleCondition)
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have : (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := mul_le_mul_of_nonneg_right hTLeG2 (by positivity)
      linarith [show sc.G * sc.G ^ 5 = sc.G ^ 6 by ring]
    have h3 : 3 ≤ sc.G ^ 6 := le_trans hThreeLeG (le_self_pow₀ hOneLeG (by norm_num))
    have h4 : sc.G ^ 7 = sc.G ^ 6 * sc.G := by ring
    have h5 : sc.G ^ 6 * 3 ≤ sc.G ^ 6 * sc.G := mul_le_mul_of_nonneg_left hThreeLeG (by positivity)
    rw [hRescale]
    push_cast
    linarith
  obtain ⟨construction, hKey, hDAux, hDz⟩ := hcx c' (by omega) w sc g hBalance hG e (boundedStepFamily h η (scaledIndicatorWeights A f)) m 0 k₁.toNat 5
    q Q (Hn + k') hCS witnesses (StageShiftBounds.consecutiveShift Hn) (StageShiftBounds.consecutive_shift_injective Hn)
    (fun u => StageShiftBounds.abs_consecutive_shift_le hOneLeHn u) t hOneLeT Rx hR1 hRxLeGPowSeven X₀ hXZero2
  obtain ⟨exactWitness, hExactSpec⟩ := hce c' (by omega) w sc g hBalance hG e (boundedStepFamily h η (scaledIndicatorWeights A f)) m 0 k₁.toNat 5 q Q
    (Hn + k') hCS h (19 / 10 * h) hsupp (le_refl _) (by linarith) J (by linarith [hH.lowerBound7]) hJCondition (12 * Θ) hMLeTwelveTheta
    hLogQLePrime hNLogY hLogSumLe2 hLogBetaTUpper witnesses (StageShiftBounds.consecutiveShift Hn) (StageShiftBounds.consecutive_shift_injective Hn) hThreeLeKPrime hkPrimeLe
    (fun u => StageShiftBounds.abs_consecutive_shift_le hOneLeHn u) hNodesNeZeroOne t hOneLeT hH.heightBound7 hFourLe5 hΛ X₀ hXZero2 construction hKey
    (fun u => by rw [hDAux u]; exact ⟨hR1, hRxLeGPowSeven⟩) hDz
  have hsq : Real.sqrt (10 * Real.log J / J) = ϖ := by
    rw [← hH.hWidthSq]
    exact Real.sqrt_sq hH.hVarpiNonneg
  have hXBound : ∀ x : ℝ, x ≤ (12 * Θ) ^ c' * Fintype.card σ * (k' * (19 / 10 * h) * t * Real.sqrt (10 * Real.log J / J) +
      (19 / 10 * h) ^ 2 + Fintype.card σ * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / sc.T) →
      x ≤ errorBudget2 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T := fun x hx => by
    rw [hsq] at hx
    exact hx.trans (StageShiftBounds.graded_piece_map_le hTwelveLe2 (by omega) (Fintype.card σ) k' t (by positivity) (by linarith)
      hH.hVarpiNonneg hTPos)
  refine ⟨construction, fun v => ?_, fun ℓ p => hXBound _ (exactWitness ℓ p), fun v => ?_⟩
  · refine ⟨fun h0 => by simpa using congrArg Prod.snd h0, fun u => ?_⟩
    have hlt : (ν v : ℝ) < (StageShiftBounds.consecutiveShift Hn u : ℝ) :=
      lt_of_le_of_lt (hH.nodes v).2 (StageShiftBounds.lt_consecutive_shift Hn u)
    have hNonzero : ν v ≠ StageShiftBounds.consecutiveShift Hn u := by
      intro h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hDiffNe : ((ν v : ℤ) : ℚ) - (StageShiftBounds.consecutiveShift Hn u : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hNonzero
    simp only [LocalModels.Data2.ratio_scalar_descends, hKey u]
    simp [shear6]
    first
      | exact hNonzero
      | (intro h0; apply hDiffNe; linarith)
      | (intro h0; apply hNonzero; linarith)
      | (intro h0; apply hNonzero; exact_mod_cast (by linarith : ((ν v : ℤ) : ℚ) = (StageShiftBounds.consecutiveShift Hn u : ℚ)))
  · have hv1 := hH.nodes v
    have hkPrimeNonneg : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    have hAbsLe3 : |((ν v : ℤ) : ℝ)| ≤ Hn + k' := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ν v))]
      linarith [hv1.2]
    have hNonzero : ∀ u : Fin k', ν v ≠ StageShiftBounds.consecutiveShift Hn u := fun u h0 => by
      have hlt := lt_of_le_of_lt hv1.2 (StageShiftBounds.lt_consecutive_shift Hn u)
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hF := hXBound _ (hExactSpec (ν v) hAbsLe3 hNonzero)
    have d1 : dist ((e.transformedFamily2 (ν v) s.y).Y X₀) ((e.transformedFamily2 (ν v) (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X₀) ≤
        ε * Real.sqrt (Fintype.card σ) :=
      (TransferCertificate.ControlledApprox.reweight 1 _ (TransferCertificate.ControlledApprox.comap2 _ s.controlled_approx_of_same_point)) X₀ hXZero2
    have d2 := hCn c' (by omega) w sc g hBalance hG e (boundedStepFamily h η (scaledIndicatorWeights A f)) m 0 k₁.toNat 5 q Q (Hn + k') hCS witnesses
      s.ζ s.good (v := ν v) (by have := hv1.1; omega) hv1.2 (by linarith) hH.lowerBound7 hH.pairRatioLowerBound hH.hWidthSq hH.hVarpiNonneg X₀ hXZero2
    have d3 := le_trans (le_abs_self _) (Real.abs_le_sqrt hF)
    have hkPrimeNe : (k' : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
    have hC : t • (IsAdmissibleZeta.gradedComponent e (fun α => (witnesses α).toRationalApproximantFamily.toStructuralData) (ν v) q).Y X₀ =
        (k' : ℝ≥0)⁻¹ • (((k' : ℝ≥0) * t) • (IsAdmissibleZeta.gradedComponent e (fun α => (witnesses α).toRationalApproximantFamily.toStructuralData) (ν v) q).Y X₀) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hkPrimeNe, one_mul]
    have hDistTriangle := dist_triangle4 (t • (e.transformedFamily2 (ν v) s.y).Y X₀)
      (t • (e.transformedFamily2 (ν v) (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X₀)
      (t • (IsAdmissibleZeta.gradedComponent e (fun α => (witnesses α).toRationalApproximantFamily.toStructuralData) (ν v) q).Y X₀)
      ((k' : ℝ≥0)⁻¹ • construction.supportFiltration.eval2 ((ν v : ℚ), (1 : ℚ)))
    have e1 := AuxiliaryTheory.MetricCone.dist_smul_smul t ((e.transformedFamily2 (ν v) s.y).Y X₀)
      ((e.transformedFamily2 (ν v) (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X₀)
    have e2 := AuxiliaryTheory.MetricCone.dist_smul_smul t ((e.transformedFamily2 (ν v) (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X₀)
      ((IsAdmissibleZeta.gradedComponent e (fun α => (witnesses α).toRationalApproximantFamily.toStructuralData) (ν v) q).Y X₀)
    have hScaledDist : dist (t • (IsAdmissibleZeta.gradedComponent e (fun α => (witnesses α).toRationalApproximantFamily.toStructuralData) (ν v) q).Y X₀)
        ((k' : ℝ≥0)⁻¹ • construction.supportFiltration.eval2 ((ν v : ℚ), (1 : ℚ))) =
        (k' : ℝ)⁻¹ * dist (construction.supportFiltration.eval2 ((ν v : ℚ), (1 : ℚ)))
          (((k' : ℝ≥0) * t) • (IsAdmissibleZeta.gradedComponent e (fun α => (witnesses α).toRationalApproximantFamily.toStructuralData) (ν v) q).Y X₀) := by
      rw [hC, AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
      simp
    rw [e1, e2, hScaledDist] at hDistTriangle
    have hTNonneg : (0 : ℝ) ≤ t := t.2
    have hScaledDistOne := mul_le_mul_of_nonneg_left d1 hTNonneg
    have hScaledDistTwo := mul_le_mul_of_nonneg_left d2 hTNonneg
    have hInvScaledDistThree := mul_le_mul_of_nonneg_left d3 (inv_nonneg.2 hkPrimeNonneg)
    have eq : (t : ℝ) * (ε * Real.sqrt (Fintype.card σ)) +
        t * (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) +
        (k' : ℝ)⁻¹ * Real.sqrt (errorBudget2 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) =
        t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
          Real.sqrt (errorBudget2 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) / k' := by
      ring
    linarith

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
