/- Reading edition
Proves, for admissible level data with profiles supported in a narrow window, a lower
bound for gram pairings of reductions modulo primes of sheared family outputs against
fibre interpolation limits.
-/

module

public import P.Zeta.P.ProfileIntegralInterpolationBound
public import P.Zeta.T.TransferPrimeFibreGramLowerBound
public import P.Zeta.F.FiberElementPrimeApprox
public import P.Zeta.P.PairedBoxPartitionBounds
public import P.Zeta.P.PerturbedResidueFibreGramBound
public import P.ZeroEstimates.P.ProjectiveRowZerosAndPrimeExclusions
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.PrimeReductionGram

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2 ZeroEstimates.EvaluationPoints

set_option maxHeartbeats 800000 in
open Classical in
theorem reduced_sheared_gram_lower (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ (D : LocalModels.Data2 w.A.M k) (δ : ℝ), 0 ≤ δ →
      (∀ u, dist (D.z u) (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ δ) →
      sc.ω.ForMostGoodPrimes ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun v => (ν v : ZMod P)) ∧ (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
        ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P ν v) = w.A.restrictValue P (D.z v)) →
          k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st - 2 * Fintype.card Pl -
              (k * (δ + σ' * (sc.T ^ c₁)⁻¹) * √(totalSelfEnergy sc.n st + Fintype.card σ) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                  (sc.T ^ c₁)⁻¹)))) ≤
            pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P ν)) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
              (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))) := by
  obtain ⟨cL, hL⟩ := FiberElementPrimeApprox.fiberElement_prime_approx_bound hS c₁
  obtain ⟨cN, hN⟩ := PairedBoxPartitionBounds.shifted_pair_partition_norm_bounds hS c₁
  refine ⟨cL + cN + 20, ?_⟩
  intro c hc w sc g hSize hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet lo hi hsupp hhi hlh
    J k ν hInj8 hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hKSigmaPrimeNonneg hLowerBound23 B' Z hNondegPair11 s hSLe5 hSNotNu D δ hδ hD
  have hT := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeT := sc.threshold_le_half
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg hTPos.le _)
  have hInvTPowLeOne : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT2)
  have hR' := hSize
  unfold ScaleConditions2 GridParameters at hR'
  obtain ⟨⟨-, -⟩, -, -, hRComponent, -, -, -, -, hRLast⟩ := hR'
  have hBetaBound := g.betaPos
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT2 (by omega)
  have hOneLtBeta : 1 < g.β := by linarith
  have hTHundredthLeT : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT2 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hKLeT : (k : ℝ) ≤ sc.T := hKBound15.trans hTHundredthLeT
  have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := hLevelSet.card_le.trans hTHundredthLeT
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hSigmaNonneg : (0 : ℝ) ≤ σ' := σ'.2
  have hOneLeSigma : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := le_trans hOneLeSigma hSigmaLeLo
  have hHiNonneg : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with hXDef5
  have hXNonneg : 0 ≤ X := mul_nonneg (mul_nonneg hSigmaNonneg (by linarith)) hTPos.le
  have hTSqLeX : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [hXDef5]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hOneLeSigma, hOneLeT, hTPos]) hTPos.le
    linarith only [this]
  have hSigmaTLeX : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) hSigmaNonneg
    rw [hXDef5]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) hTPos.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [hTSqLeX, hOneLeT2]
  have hSigmaTProdLeXCube : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hTSqLeX 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul hSigmaTLeX h1 (by positivity) hXNonneg
      _ = X ^ 3 := by ring
  have hLevelHeight := hLevelSet.one_le_height_of_totalRadius_pos
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.lambda_pos2
  have hLogDivNonneg : 0 ≤ Real.log (2 * H) / sc.ω.Λ := div_nonneg hLogTwoHNonneg hΛ.le
  have hdiff : ∀ a b : ℤ, (|a| : ℝ) ≤ H → (|b| : ℝ) ≤ H → a ≠ b →
      sc.ω.ForMostGoodPrimes (Real.log (2 * H) / sc.ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ (a - b) := by
    intro a b ha hb hab
    have hNonzero : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (ZeroEstimates.RangeBounds.forMostGoodPrimes_not_dvd sc.ω hNonzero) ?_ (fun P _ h => h)
    have h1 : (0 : ℝ) < |((a - b : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hNonzero)
    have h2 : |((a - b : ℤ) : ℝ)| ≤ 2 * H := by
      push_cast
      calc |(a : ℝ) - b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hΛ.le
  have hM2 := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2)
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun i P => ¬ ((P : ℕ) : ℤ) ∣ (ν i.1 - ν i.2))
    fun i hi => hdiff _ _ (hNuAbsLe2 _) (hNuAbsLe2 _) fun h => (Finset.mem_filter.1 hi).2 (hInj8 h)
  have hM3 := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω (Finset.univ : Finset (Fin k))
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun u P => ¬ ((P : ℕ) : ℤ) ∣ (s - ν u))
    fun u _ => hdiff _ _ hSLe5 (hNuAbsLe2 u) (hSNotNu u)
  have hM1 := hL c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet J ν hKBound15 hNuAbsLe2 s hSLe5 B' Z hNondegPair11
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM1 hM2) hM3) ?_ ?_
  · rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2).card : ℝ) ≤ (k : ℝ) * k := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) (fun i => i.1 ≠ i.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have e1 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ =
        ((k : ℝ) + 1) ^ 2 * (Real.log (2 * H) / sc.ω.Λ) := by ring
    rw [e1]
    nlinarith only [mul_le_mul_of_nonneg_right hcard hLogDivNonneg, mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) hLogDivNonneg]
  rintro P hPIn ⟨⟨hPointEq, hs1⟩, hSqrtLe⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPIn
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinj : Function.Injective fun u => ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u v huv
    by_contra hNonzero
    exact hs1 (v, u) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hNonzero h.symm⟩)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 huv)
  refine ⟨hinj, fun v h => hSqrtLe v (Finset.mem_univ v) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h), ?_⟩
  intro z hz
  have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hPIn).2
  have hLoLeP : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.bounded2 P hPIn).1
  have hLePOfTwiceLeXCube : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.Lambda_le_Y_sq
    nlinarith only [h1, h2, h3, h4, hLowerBound23, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : Uniform2 fun o => liftAdd (B' o) (Z o) := Uniform2.comp hNondegPair11 shiftAdd_isBalanced
  have hTauBound := sc.tauPos
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.tPowInvPos
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le hTPos.le
    have hOneDivTLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith [sc.power_bound]
    exact sc.tauBound2.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have hJHat := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPLeY _
    have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have hQNonneg2 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left hQNonneg2 hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, hEProperty, hEApprox⟩ := exists_reduction_close (X := fun α o => liftAdd (B' o) (Z o) α) hUX hm
  have hELiftApprox : Bounds5 sc.τ E (fun α => lift2 fun o => liftAdd (B' o) (Z o) α) := by
    refine ⟨hEProperty, fun α => (hEApprox α).trans ?_⟩
    have hQNonneg2 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ hQNonneg2]
    exact hle α
  obtain ⟨hx, -, hy⟩ := hPointEq hSevenLeP E hELiftApprox
  have hst : ∀ α, IsDecreasingProfile sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := hLevelSet.toBoundedStep α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans hLevelSet.depth hj)⟩
  have hSupportInterval : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ hNonzero
    obtain ⟨i, -, hi'⟩ := hLevelSet.supp α j μ hNonzero
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at hi'
    have hOneLeExpIEta : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left hOneLeExpIEta hBetaBound.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ hNonzero).2]⟩
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have hThreeLeP : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have hNLeT : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.depthBound2, hOneLeLogY, hNNonneg]
  have hHiLeQuarterSigmaT : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right hKLeT hSigmaNonneg
    linarith only [this, hKSigmaPrimeNonneg]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine hLePOfTwiceLeXCube _ (mul_nonneg (by positivity) hHiNonneg) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [hNLeT, hNNonneg]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 hHiLeQuarterSigmaT hHiNonneg (mul_nonneg (by positivity) (by linarith))
    have hExpEqPow2 : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have hMulEq12 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, hExpEqPow2, hMulEq12, h5, hSigmaTProdLeXCube, hT]
  have hHiSuccLeP : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, hKNonneg, mul_nonneg (sq_nonneg (sc.n : ℝ)) hKNonneg]
    have h2 := mul_le_mul_of_nonneg_right h1 hHiNonneg
    linarith
  have hsq : totalSelfEnergy sc.n st ≤ Fintype.card σ * m :=
    PairedBoxPartitionBounds.profile_gram_sum_le_card_mul_depth hLevelSet.toBoundedStep hLevelSet.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have hMLeT : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hLevelSet.depth) hNLeT
  have hStBoundLeTSq : totalSelfEnergy sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul hCardSigmaLeT hMLeT (Nat.cast_nonneg _) hTPos.le
    nlinarith only [this, hsq]
  have hSumLogQLeTSq : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hLevelSet.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [hCardSigmaLeT, hTPos, hT]
  have haN : √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hStBoundLeTSq, hSumLogQLeTSq, hCardSigmaLeT, hOneLeT2])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, norm2 (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) ≤
      √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [ArithmeticModel.norm_reduce]
    rcases isEmpty_or_nonempty σ with hSigma18 | hSigma18
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (pair2 B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z) = 0 := by
        show (TransferCertificate.comap2 (fun V : Box Q × Box N => liftAdd V.1 V.2) shiftAdd_isBalanced
            (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u))).Y (pair2 B' Z) ⊞₂
            (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (pair2 B' Z o).1) = 0
        rw [h1, partitionElement_const, MetricCone.smul_zero2, box_zero]
        show StructuralData.lowerProfile _ _ = 0
        simp [StructuralData.lowerProfile, coneSum, Finset.univ_eq_empty]
      rw [h0]
      simp [norm2]
    · have h := (hN c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet J (ν u) (hNuAbsLe2 u) B' Z hNondegPair11).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hReducedYNormLe : norm2 (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))) ≤
      √(totalSelfEnergy sc.n st + Fintype.card σ) := by
    rw [ArithmeticModel.norm_reduce]
    rcases isEmpty_or_nonempty σ with hSigma18 | hSigma18
    · have h0 : (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)) = 0 := by
        show StructuralData.lowerProfile _ _ = 0
        simp [StructuralData.lowerProfile, coneSum, Finset.univ_eq_empty]
      rw [h0]
      simp [norm2]
    · have h := (hN c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet J s hSLe5 B' Z hNondegPair11).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hsize : 8 * √(sc.n : ℝ) * (k * (σ' * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) +
      2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹))) ≤ (P : ℕ) := by
    have hSqrtAddInvNonneg : 0 ≤ √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹ :=
      add_nonneg (Real.sqrt_nonneg _) hε0
    refine hLePOfTwiceLeXCube _ (mul_nonneg (by positivity) (mul_nonneg hKNonneg (mul_nonneg hSigmaNonneg hSqrtAddInvNonneg))) ?_
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hNLeT, hOneLeT2])
        _ = sc.T := Real.sqrt_sq hTPos.le
    have hSigmaMulSqrtBound : (σ' : ℝ) * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹) ≤ σ' * (4 * sc.T) := mul_le_mul_of_nonneg_left (by linarith) hSigmaNonneg
    have hKProductLe := mul_le_mul hKLeT hSigmaMulSqrtBound (mul_nonneg hSigmaNonneg hSqrtAddInvNonneg) hTPos.le
    have hSqrtNProductLe := mul_le_mul (show 8 * √(sc.n : ℝ) ≤ 8 * sc.T by linarith) hKProductLe
      (mul_nonneg hKNonneg (mul_nonneg hSigmaNonneg hSqrtAddInvNonneg)) (by linarith)
    have hExpEqPow2 : 8 * sc.T * (sc.T * (σ' * (4 * sc.T))) = 32 * (σ' * sc.T ^ 3) := by ring
    have hMulEq12 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T ^ 2 * (σ' * sc.T ^ 3) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 3 := mul_nonneg hSigmaNonneg (pow_nonneg hTPos.le 3)
    have hHundredMulLeTSqMul : 100 * (σ' * sc.T ^ 3) ≤ sc.T ^ 2 * (σ' * sc.T ^ 3) := mul_le_mul_of_nonneg_right (by nlinarith only [hT]) h5
    nlinarith only [hSqrtNProductLe, hExpEqPow2, hMulEq12, h5, hHundredMulLeTSqMul, hSigmaTProdLeXCube]
  have hzr : ∀ u, dist (w.A.restrictValue P (D.z u))
      (σ' • w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) ≤ δ := by
    intro u
    rw [← ArithmeticModel.reduce_smul]
    exact (w.reduceFiltration_dist_le P _ _).trans (hD u)
  have key := ZetaTheory.InterpolationGramBounds.interpolation_gram_lower_bound w e st sc.n hst hLevelSet.interlacedProfile hLevelSet.le_one hsupp hOneLeLo hlh hhi hSupportInterval P hSevenLeP hHiSuccLeP
    E hEProperty ν hinj σ' hSigmaLeLo
    (fun u => w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)))
    (t := (sc.T ^ c₁)⁻¹) (δ₁ := δ)
    (normSqBound := √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ)) hε0 hx hnx s
    (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))) hy
    (fun u => w.A.restrictValue P (D.z u)) hzr hp hsize z hz
  refine le_trans ?_ key
  have hc0 : (0 : ℝ) ≤ k * (δ + σ' * (sc.T ^ c₁)⁻¹) :=
    mul_nonneg hKNonneg (add_nonneg hδ (mul_nonneg hSigmaNonneg hε0))
  have t1 := mul_le_mul_of_nonneg_left hReducedYNormLe hc0
  linarith

end ZetaTheory.IsAdmissibleZeta.PrimeReductionGram
