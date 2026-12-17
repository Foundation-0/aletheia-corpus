/- Reading edition
Proves a lower bound for gram pairings of prime reductions of sheared outputs against
fibre interpolation limits evaluated at points from three branch matrix constructions.
-/

module

public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.S.SupportFiberLimitTransfer
public import P.Zeta.U.UnitProfileResidueBound
public import P.Zeta.F.FiberElementPrimeApprox
public import P.Zeta.P.PairedBoxPartitionBounds
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.ZeroEstimates.W.WeightedPrimeReductionInjectivity
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.ZeroEstimates.P.ProjectiveRowZerosAndPrimeExclusions
public import P.Zeta.M.ModPrimeDistinctnessAndRealBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsAdmissibleZeta.ThreeBranchReduction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2 ZeroEstimates.EvaluationPoints
set_option maxHeartbeats 800000 in
open Classical in
theorem three_branch_reduced_gram_lower (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
      4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ (D : LocalModels.Data2 w.A.M (k + 1)) (δ : ℝ), 0 ≤ δ →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ δ) →
      dist (D.z (Fin.last k)) (lo.toNNReal • partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B'))) ≤ δ →
      sc.ω.ForMostGoodPrimes ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun u => ((SupportFiberLimitTransfer.threeBranchMatrices ν v u : ℤ) : ZMod (P : ℕ))) ∧
        (∀ u, ((SupportFiberLimitTransfer.threeBranchMatrices ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ))) ∧
        ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
          (∀ u, z (intLiftPoints P (SupportFiberLimitTransfer.threeBranchMatrices ν v) u) = w.A.restrictValue P (D.z u)) →
          k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st + lo * upperTotalWeight e sc.n st - 2 * Fintype.card Pl -
              ((((k + 1) * δ + k * σ' * (sc.T ^ c₁)⁻¹ +
                    lo * (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ c₁)⁻¹)) *
                  √(totalSelfEnergy sc.n st + Fintype.card σ)) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                    (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
                    √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ c₁)⁻¹))) ≤
            pairing2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P (SupportFiberLimitTransfer.threeBranchMatrices ν v))) z ((s : algClosureZMod P) : OnePoint (algClosureZMod P)))
              (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))) := by
  obtain ⟨cL, hL⟩ := FiberElementPrimeApprox.fiberElement_prime_approx_bound hS (c₁ + 1)
  obtain ⟨cR, hR⟩ := UnitProfileResidueBound.unitProfile_residue_bound hS (c₁ + 1)
  obtain ⟨cN, hN⟩ := PairedBoxPartitionBounds.shifted_pair_partition_norm_bounds hS c₁
  obtain ⟨cU, hU⟩ := PairedBoxPartitionBounds.shifted_pair_partition_path_approx
  refine ⟨cL + cR + cN + cU + 20, ?_⟩
  intro c hc w sc g hSize hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet lo hi hsupp hhi hlh
    denominator3 hLiftValid hEval13 Θ hΘ J k ν hNuInj hThreeLeK2 hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hKSigmaPrimeNonneg hLowerBound23 B' Z hNondegPair11 s hSLe5 hSNotNu v hWitness hNuNeV hSNe2 D δ hδ hD hWeightBound22
  have hT := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeT := sc.threshold_le_half
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg hTPos.le _)
  have hInvTPowLeOne : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT2)
  have hε'0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hTPos.le _)
  have hTi : sc.T⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hTPos (by norm_num)]
    linarith
  have hε2 : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have := mul_le_mul_of_nonneg_left hTi hε0
    linarith
  have hInvTPowSuccLe : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by linarith
  have hInvTPowSuccLeOne : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := hInvTPowSuccLe.trans hInvTPowLeOne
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
  have hLoNonneg : (0 : ℝ) ≤ lo := by linarith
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
  have hPointEstimate := PrimeReductionBounds.for_most_primes_injective_and_ne_mod sc.ω ν hNuInj hLevelHeight hNuAbsLe2 s hSLe5 hSNotNu v hWitness hNuNeV hSNe2
  have hLogQLeMin : ∀ α, Real.log (Q α) ≤ min Θ sc.T := fun α =>
    le_min (hΘ α) ((hLevelSet.hLogQLe6 α).trans (by linarith))
  have hM1 := hL c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet J ν hKBound15 hNuAbsLe2 s hSLe5 B' Z hNondegPair11
  have hM2 := hR c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet denominator3 hLiftValid hEval13 (min Θ sc.T) hLogQLeMin B' Z hNondegPair11 v hWitness
  obtain ⟨heq1, -⟩ := hU c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet B' Z hNondegPair11 v hWitness 1
  simp only [one_smul] at heq1
  clear hL hR hU
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM1 hM2) hPointEstimate) ?_ ?_
  · linarith
  rintro P hPIn ⟨⟨m1, hEvalExists⟩, hinj, hNonzero⟩
  refine ⟨hinj, hNonzero, fun z hz => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPIn
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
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
  obtain ⟨hx, -, hy⟩ := m1 hSevenLeP E hELiftApprox
  obtain ⟨ev, hEvalSpec, hEvalEstimate⟩ := hEvalExists hSevenLeP E hELiftApprox
  rw [heq1] at hEvalEstimate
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
    have hSigmaProductEq : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have hSigmaMulTReorder : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, hSigmaProductEq, hSigmaMulTReorder, h5, hSigmaTProdLeXCube, hT]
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
  have hSqrtLogSumLeTwoT : √(2 * ∑ α, Real.log (Q α)) ≤ 2 * sc.T := by
    calc √(2 * ∑ α, Real.log (Q α)) ≤ √((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [hSumLogQLeTSq, hOneLeT2])
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, norm2 (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) ≤
      √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [ArithmeticModel.norm_reduce]
    rcases isEmpty_or_nonempty σ with hIsEmpty | hIsEmpty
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
    rcases isEmpty_or_nonempty σ with hIsEmpty | hIsEmpty
    · have h0 : (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)) = 0 := by
        show StructuralData.lowerProfile _ _ = 0
        simp [StructuralData.lowerProfile, coneSum, Finset.univ_eq_empty]
      rw [h0]
      simp [norm2]
    · have h := (hN c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet J s hSLe5 B' Z hNondegPair11).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hReducedNormBound : norm2 (w.A.restrictValue P (partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B')))) ≤
      √(2 * ∑ α, Real.log (Q α)) := by
    rw [ArithmeticModel.norm_reduce]
    obtain ⟨-, -, h0, h1⟩ := hN c (by omega) w sc g hSize hG e st m l L q₀ N Q H hLevelSet J s hSLe5 B' Z hNondegPair11
    rcases hWitness with rfl | rfl
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h0)
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  clear hN
  have hSqrtNonneg : 0 ≤ √(10 * Real.log denominator3 / denominator3) := Real.sqrt_nonneg _
  have hSqrtLogRatioLeFour : √(10 * Real.log denominator3 / denominator3) ≤ 4 := by
    have hDenomPos : (0 : ℝ) < denominator3 := by linarith
    have h1 : Real.log denominator3 ≤ denominator3 := (Real.log_le_sub_one_of_pos hDenomPos).trans (by linarith)
    have h2 : 10 * Real.log denominator3 / denominator3 ≤ 4 ^ 2 := by
      rw [div_le_iff₀ hDenomPos]; nlinarith
    calc √(10 * Real.log denominator3 / denominator3) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt h2
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hSqrtCardSigmaLeT : √(Fintype.card σ : ℝ) ≤ sc.T := by
    calc √(Fintype.card σ : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hCardSigmaLeT, hOneLeT2])
      _ = sc.T := Real.sqrt_sq hTPos.le
  have hSqrtCardThetaNonneg : 0 ≤ √(Fintype.card σ : ℝ) * Θ := by
    rcases isEmpty_or_nonempty σ with hIsEmpty | hIsEmpty
    · simp [Fintype.card_eq_zero]
    · obtain ⟨α⟩ := hIsEmpty
      have hq : (1 : ℝ) ≤ Q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q α))
      exact mul_nonneg (Real.sqrt_nonneg _) ((Real.log_nonneg hq).trans (hΘ α))
  have hSqrtErrorSumNonneg : 0 ≤ √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ (c₁ + 1))⁻¹ :=
    dist_nonneg.trans hEvalEstimate
  have hSqrtErrorSumBound2 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ c₁)⁻¹ := by
    have h1 : √(Fintype.card σ : ℝ) * min Θ sc.T ≤ √(Fintype.card σ : ℝ) * Θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 hSqrtNonneg
    linarith
  have hSqrtErrorSumBound : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      5 * sc.T ^ 2 := by
    have a1 : √(Fintype.card σ : ℝ) * √(10 * Real.log denominator3 / denominator3) ≤ sc.T * 4 :=
      mul_le_mul hSqrtCardSigmaLeT hSqrtLogRatioLeFour hSqrtNonneg hTPos.le
    have a2 : (√(Fintype.card σ : ℝ) * √(10 * Real.log denominator3 / denominator3)) * min Θ sc.T ≤
        (√(Fintype.card σ : ℝ) * √(10 * Real.log denominator3 / denominator3)) * sc.T :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (Real.sqrt_nonneg _) hSqrtNonneg)
    have a3 := mul_le_mul_of_nonneg_right a1 hTPos.le
    have e1 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log denominator3 / denominator3) =
        (√(Fintype.card σ : ℝ) * √(10 * Real.log denominator3 / denominator3)) * min Θ sc.T := by ring
    nlinarith only [a2, a3, e1, hInvTPowSuccLeOne, hOneLeT2]
  have hScaledNormSumBound : 8 * √(sc.n : ℝ) * (σ' * ∑ u, (norm2 (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y
      (pair2 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) + lo * (norm2 (w.A.restrictValue P (partitionValue w.A.toEquivariantModel
      (pair2 (shearedUpper e v Z) (shearedUpper e v B')))) + (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log denominator3 / denominator3) +
      (sc.T ^ (c₁ + 1))⁻¹))) ≤ (P : ℕ) := by
    have hNormSumBound : ∑ u, (norm2 (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y
        (pair2 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 4 * sc.T ^ 2 := by
      have h1 : ∑ u, (norm2 (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y
          (pair2 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ ∑ _u : Fin k, (3 * sc.T + 1) :=
        Finset.sum_le_sum fun u _ => add_le_add ((hnx u).trans haN) hInvTPowSuccLeOne
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right hKLeT (show (0 : ℝ) ≤ 3 * sc.T + 1 by linarith)
      have e1 : sc.T * (3 * sc.T + 1) = 3 * sc.T ^ 2 + sc.T := by ring
      have h3 : sc.T ≤ sc.T ^ 2 := by nlinarith only [hOneLeT2]
      linarith
    have hTwoTLeTSq : 2 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
    have hPairNormSumBound : norm2 (w.A.restrictValue P (partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B')))) +
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 6 * sc.T ^ 2 := by
      linarith only [hReducedNormBound, hSqrtLogSumLeTwoT, hSqrtErrorSumBound, hTwoTLeTSq]
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hNLeT, hOneLeT2])
        _ = sc.T := Real.sqrt_sq hTPos.le
    exact PrimeReductionBounds.weighted_sum_le_of_cube_bound hT hSigmaNonneg hLoNonneg (hlh.trans hHiLeQuarterSigmaT) hsn hNormSumBound hPairNormSumBound hSigmaTProdLeXCube (Real.sqrt_nonneg _) hLePOfTwiceLeXCube
  have hzx : ∀ u : Fin k, dist (z (intLiftPoints P (SupportFiberLimitTransfer.threeBranchMatrices ν v) u.castSucc))
      (σ' • w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) ≤ δ := by
    intro u
    rw [hz u.castSucc, ← ArithmeticModel.reduce_smul]
    exact (w.reduceFiltration_dist_le P _ _).trans (hD u)
  have hz₀ : dist (z (intLiftPoints P (SupportFiberLimitTransfer.threeBranchMatrices ν v) (Fin.last k)))
      (lo.toNNReal • w.A.restrictValue P (partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B')))) ≤ δ := by
    rw [hz (Fin.last k), ← ArithmeticModel.reduce_smul]
    exact (w.reduceFiltration_dist_le P _ _).trans hWeightBound22
  have key := SupportFiberLimitTransfer.le_gram_support_fiber_limit w e st sc.n hst hLevelSet.interlacedProfile hLevelSet.le_one hsupp hOneLeLo hlh hhi hSupportInterval P hSevenLeP hHiSuccLeP
    E hEProperty hThreeLeK2 ν v hinj s (fun u h => hNonzero u h.symm) σ' hσ1 hSigmaLeLo
    (fun u => w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)))
    (w.A.restrictValue P (partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B'))))
    (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))))
    (δ := δ) hx ⟨ev, hEvalSpec, hEvalEstimate⟩ hy z hzx hz₀ hp hScaledNormSumBound
  refine le_trans (sub_le_sub_left (add_le_add ?_ ?_) _) key
  · have hErrorSumNonneg : 0 ≤ ((k : ℝ) + 1) * δ + k * σ' * (sc.T ^ (c₁ + 1))⁻¹ + lo *
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ (c₁ + 1))⁻¹) :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) hδ) (mul_nonneg (mul_nonneg hKNonneg hSigmaNonneg) hε'0))
        (mul_nonneg hLoNonneg hSqrtErrorSumNonneg)
    refine (mul_le_mul_of_nonneg_left hReducedYNormLe hErrorSumNonneg).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left hInvTPowSuccLe (mul_nonneg hKNonneg hSigmaNonneg)
    have h2 := mul_le_mul_of_nonneg_left hSqrtErrorSumBound2 hLoNonneg
    linarith
  · have hS : σ' * ∑ u, (norm2 (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y
        (pair2 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
        k * (σ' * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹)) := by
      have h1 : ∑ u, (norm2 (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y
          (pair2 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
          k * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹) := by
        calc _ ≤ ∑ _u : Fin k, (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
              (sc.T ^ c₁)⁻¹) := Finset.sum_le_sum fun u _ => add_le_add (hnx u) hInvTPowSuccLe
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 hSigmaNonneg
      have e1 : (σ' : ℝ) * (k * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) = k * (σ' * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) := by ring
      linarith
    have hL2 := mul_le_mul_of_nonneg_left (add_le_add hReducedNormBound hSqrtErrorSumBound2) hLoNonneg
    have hS0 : 0 ≤ k * (σ' * (√(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ c₁)⁻¹) := by
      have h1 : 0 ≤ √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) := mul_nonneg hSqrtCardThetaNonneg hSqrtNonneg
      have h2 : 0 ≤ √(2 * ∑ α, Real.log (Q α)) := Real.sqrt_nonneg _
      have h3 : 0 ≤ √(2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := Real.sqrt_nonneg _
      exact add_nonneg (mul_nonneg hKNonneg (mul_nonneg hSigmaNonneg (by linarith))) (mul_nonneg hLoNonneg (by linarith))
    have e2 : lo * (√(2 * ∑ α, Real.log (Q α)) + (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) +
        (sc.T ^ c₁)⁻¹)) = lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ c₁)⁻¹) := by ring
    refine (mul_le_mul_of_nonneg_left ?_ hε'0).trans (mul_le_mul_of_nonneg_right hInvTPowSuccLe hS0)
    linarith

end ZetaTheory.IsAdmissibleZeta.ThreeBranchReduction
