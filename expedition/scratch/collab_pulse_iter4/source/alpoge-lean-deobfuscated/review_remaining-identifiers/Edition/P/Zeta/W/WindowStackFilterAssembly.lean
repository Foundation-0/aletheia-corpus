/- Reading edition
Proves a gram lower bound for points near an isometric image of scaled points, then
assembles window-family approximants under scaling and modulus hypotheses into the stacked
filter existence statement.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import P.Zeta.W.WindowFamilyStackFilter
public import P.Zeta.R.RowProfileFilter
public import P.Zeta.S.ScaledWindowFibreCut
public import P.Zeta.W.WindowRefinementStep
public import P.Zeta.W.WindowIndicatorTable
public import P.Zeta.F.FilterNumericalInequalities
public import P.Zeta.F.FilterParameterMonotonicity
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowFamilyStackFilter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem gram_lower_bound_of_near_image {Y X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MetricSpace Y] [MetricCone Y]
    [CompleteCATZeroSpace Y] (ι : Y → X) (hι : ∀ u v, pairing2 (ι u) (ι v) = pairing2 u v) {a b : X} {x g : Y} {ϖ : ℝ≥0}
    (hϖ : 0 < (ϖ : ℝ)) {L δ M : ℝ} (hL : L * ϖ ≤ pairing2 x g) (ha : dist a (ι (ϖ⁻¹ • x)) ≤ δ)
    (hb : dist b (ι g) ≤ δ) (hna : norm2 a ≤ M) (hnb : norm2 b ≤ M) :
    L - (δ * M + (M + δ) * δ) ≤ pairing2 a b := by
  have hInnerDiffB := abs_inner_sub_le_norm_mul_dist a b (ι g)
  have hInnerDiffA := abs_inner_sub_le_norm_mul_dist (ι g) a (ι (ϖ⁻¹ • x))
  rw [inner_comm (ι g) a, inner_comm (ι g) (ι (ϖ⁻¹ • x)), hι, inner_smul_left2] at hInnerDiffA
  have hng : norm2 (ι g) ≤ M + δ := by
    have h1 : norm2 (ι g) ≤ dist (ι g) b + norm2 b := by
      show dist (ι g) 0 ≤ dist (ι g) b + dist b 0
      exact dist_triangle _ _ _
    rw [dist_comm] at h1
    linarith
  have hNormANonneg : 0 ≤ norm2 a := dist_nonneg
  have hNormIotaGNonneg : 0 ≤ norm2 (ι g) := dist_nonneg
  have hDistBIotaGNonneg : 0 ≤ dist b (ι g) := dist_nonneg
  have hDistAIotaSmulNonneg : 0 ≤ dist a (ι (ϖ⁻¹ • x)) := dist_nonneg
  have hLLeScaledGram : L ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * pairing2 x g := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ hϖ]
    linarith [mul_comm L (ϖ : ℝ)]
  have e1 : norm2 a * dist b (ι g) ≤ M * δ := mul_le_mul hna hb hDistBIotaGNonneg (hNormANonneg.trans hna)
  have e2 : norm2 (ι g) * dist a (ι (ϖ⁻¹ • x)) ≤ (M + δ) * δ := mul_le_mul hng ha hDistAIotaSmulNonneg (hNormIotaGNonneg.trans hng)
  have a1 := (abs_le.mp hInnerDiffB).1
  have a2 := (abs_le.mp hInnerDiffA).1
  linarith

theorem exists_window_stack_approximant (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : InfiniteDepthScaling, ScaleBounds7 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], isModuliDominated ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q' α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ B : SampleDomain → ResidueBox (κ := κ) Q', Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
        5 * κ * (tetrahedralNumber m : ℝ) * (indicatorWeight - ε / 2) - 1 / 2 ≤ pairing2 (w.A.restrictValue P ((windowFamily (κ := κ) ϖ R' K).Y B)) (w.A.restrictValue P ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y B)) := by
  obtain ⟨thetaExponent, boundExponent, ha⟩ := exists_window_stack_filter hH
  obtain ⟨jumpExponent, hj⟩ := WindowRefinementStep.exists_row_profile_filter
  obtain ⟨scaleParameter, cs, hs⟩ := WindowRefinementStep.exists_window_refinement_step hH
  obtain ⟨ce, he⟩ := scaled_error_five_mul_poly_le_one (thetaExponent + 1) (thetaExponent + 1)
  refine ⟨thetaExponent + scaleParameter, boundExponent + jumpExponent + cs + ce + 10, ?_⟩
  intro w sc g hE ε Θ r κ m N scaleIndex ϖ i₀ kl logTwoSteps hS R' hOneLeScale hRBound sc' hEPrime hω hT hG hn Q' hQPrimePos hQPrimePowerCondition hQPrimeAux K J' B hB
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : ∀ c', c' ≤ boundExponent + jumpExponent + cs + ce + 10 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneLeTheta h).trans hS.baseLe2
  have hTPowLeBeta : sc.T ^ (boundExponent + jumpExponent + cs + ce + 10) ≤ g.β := hE.width_params_exist.2.2.2.1
  have hHundredLeBeta : (100 : ℝ) ≤ g.β := le_trans hHundredLeT (le_trans (le_self_pow₀ hOneLeT (by omega)) hTPowLeBeta)
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hlo : (g.β * sc.T) ^ (boundExponent + jumpExponent + cs + ce + 10) ≤ sc.lo := hE.width_params_exist.2.2.2.2.1
  have hQBoundAtExponent : isModuliDominated ((g.β * sc.T) ^ boundExponent) Q' := hQPrimePowerCondition.mono (pow_le_pow_right₀ hOneLeBetaT (by omega))
  have hQBoundAtCs : isModuliDominated ((g.β * sc.T) ^ cs) Q' := hQPrimePowerCondition.mono (pow_le_pow_right₀ hOneLeBetaT (by omega))
  obtain ⟨-, -, hnx, hny⟩ := ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega))
    R' hOneLeScale hRBound sc' (hEPrime.mono (by omega)) hω hT hG hn Q' hQBoundAtExponent hQPrimeAux K J' B hB
  have hmn : m ≤ sc.n := hS.mLeR.trans hS.r_le_n
  have hMLeTheta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.mLeR).trans hS.r_le
  have hj' := hj w sc g (hE.mono (by omega)) Θ hHundredLeTheta (hThetaPowLeT jumpExponent (by omega)) κ m hMLeTheta hS.kappaLe Q'
    (WindowRefinementStep.windowTable g m i₀ kl logTwoSteps) J' B hB
  have hs' := hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega))
    R' hOneLeScale hRBound sc' (hEPrime.mono (by omega)) hω hT hG hn Q' hQBoundAtCs hQPrimeAux K B hB
  have hThetaApplied := he sc Θ hHundredLeTheta (hThetaPowLeT ce (by omega))
  have hLowDigitSumMono : PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 5 := low_digit_sum_le_succ sc 4
  have hLowDigitSumFourNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hLowDigitSumLeOne2 : PrimePowerApproximation.lowDigitSum sc 4 ≤ 1 := scaled_error_le_one sc 4
  have hDigitErrorLeHalf : PrimePowerApproximation.lowDigitSum sc 4 * Θ ^ thetaExponent + (Θ ^ thetaExponent + PrimePowerApproximation.lowDigitSum sc 4) * PrimePowerApproximation.lowDigitSum sc 4 ≤ 1 / 2 := by
    have hThetaPowSucc : Θ ^ (thetaExponent + 1) = Θ ^ thetaExponent * Θ := pow_succ Θ thetaExponent
    have hThetaPowNonneg : 0 ≤ Θ ^ thetaExponent := by positivity
    have hOneLeThetaPow : 1 ≤ Θ ^ thetaExponent := one_le_pow₀ hOneLeTheta
    have h5 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := hLowDigitSumFourNonneg.trans hLowDigitSumMono
    have hScaledFiveLeThird : PrimePowerApproximation.lowDigitSum sc 5 * (Θ ^ thetaExponent * Θ) ≤ 1 / 3 := by
      have h := hThetaApplied
      rw [hThetaPowSucc] at h
      have e : PrimePowerApproximation.lowDigitSum sc 5 * (1 + Θ ^ thetaExponent * Θ + 2 * (Θ ^ thetaExponent * Θ)) =
          PrimePowerApproximation.lowDigitSum sc 5 + 3 * (PrimePowerApproximation.lowDigitSum sc 5 * (Θ ^ thetaExponent * Θ)) := by ring
      rw [e] at h
      linarith
    have h7 : PrimePowerApproximation.lowDigitSum sc 5 * Θ ^ thetaExponent ≤ 1 / 300 := by
      have h1 : PrimePowerApproximation.lowDigitSum sc 5 * Θ ^ thetaExponent * 100 ≤ PrimePowerApproximation.lowDigitSum sc 5 * Θ ^ thetaExponent * Θ :=
        mul_le_mul_of_nonneg_left hHundredLeTheta (by positivity)
      have e2 : PrimePowerApproximation.lowDigitSum sc 5 * (Θ ^ thetaExponent * Θ) = PrimePowerApproximation.lowDigitSum sc 5 * Θ ^ thetaExponent * Θ := by ring
      linarith
    have hDigitSumFiveLe : PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 / 300 := by
      have := le_mul_of_one_le_right h5 hOneLeThetaPow
      linarith
    have hScaledDigitSumFourLe : PrimePowerApproximation.lowDigitSum sc 4 * Θ ^ thetaExponent ≤ 1 / 300 := le_trans (mul_le_mul_of_nonneg_right hLowDigitSumMono hThetaPowNonneg) h7
    have hDigitSumFourLe : PrimePowerApproximation.lowDigitSum sc 4 ≤ 1 / 300 := hLowDigitSumMono.trans hDigitSumFiveLe
    have hDigitSumFourSqLe : PrimePowerApproximation.lowDigitSum sc 4 * PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 4 * 1 := mul_le_mul_of_nonneg_left hLowDigitSumLeOne2 hLowDigitSumFourNonneg
    have hDigitErrorExpansion : PrimePowerApproximation.lowDigitSum sc 4 * Θ ^ thetaExponent + (Θ ^ thetaExponent + PrimePowerApproximation.lowDigitSum sc 4) * PrimePowerApproximation.lowDigitSum sc 4 =
        2 * (PrimePowerApproximation.lowDigitSum sc 4 * Θ ^ thetaExponent) + PrimePowerApproximation.lowDigitSum sc 4 * PrimePowerApproximation.lowDigitSum sc 4 := by ring
    linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]
      linarith [sc.power_bound, (div_le_one hTPos).mpr hOneLeT, show 1 / sc.T ≤ 1 from (div_le_one hTPos).mpr hOneLeT]
    exact sc.tauBound2.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le hTPos.le) he)
  have hThetaLeT : Θ ≤ sc.T := by simpa using hThetaPowLeT 1 (by omega)
  have hHundredTLeBetaT : 100 * sc.T ≤ g.β * sc.T := mul_le_mul_of_nonneg_right hHundredLeBeta hTPos.le
  have hHundredLeBetaT : 100 ≤ g.β * sc.T := by linarith
  have hTLeBetaT : sc.T ≤ g.β * sc.T := by linarith
  have hBetaTLtLo : g.β * sc.T < sc.lo := by
    have h1 : g.β * sc.T < (g.β * sc.T) ^ 2 := by
      have hOneLtBetaT : 1 < g.β * sc.T := by linarith
      calc g.β * sc.T = g.β * sc.T * 1 := (mul_one _).symm
        _ < g.β * sc.T * (g.β * sc.T) := mul_lt_mul_of_pos_left hOneLtBetaT (by linarith)
        _ = (g.β * sc.T) ^ 2 := (sq _).symm
    have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (boundExponent + jumpExponent + cs + ce + 10) := pow_le_pow_right₀ hOneLeBetaT (by omega)
    linarith
  have hBetaPos := g.etaPos
  have hε0 := hS.ε_pos
  have hEtaPos := g.betaPos
  have hExpIndexPos : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
  have hOneLeExp : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hVarpiPos : (0 : ℝ) < ϖ := by rw [hS.varpiEq]; positivity
  have hFiveWeightEq : ((5 * ϖ : ℝ≥0) : ℝ) = 2 * (g.β * Real.exp (i₀ * g.η)) := by push_cast; rw [hS.varpiEq]; ring
  have hOneLeFiveVarpi : (1 : ℝ≥0) ≤ 5 * ϖ := by
    have : (1 : ℝ) ≤ ((5 * ϖ : ℝ≥0) : ℝ) := by
      rw [hFiveWeightEq]
      have := le_mul_of_one_le_right hEtaPos.le hOneLeExp
      linarith
    exact_mod_cast this
  have hTwoLeExp : 2 ≤ Real.exp (logTwoSteps * g.η) := by
    have h1 : Real.log 2 / g.η ≤ logTwoSteps := by rw [hS.hKTwoEq]; exact Nat.le_ceil _
    have h2 : Real.log 2 ≤ logTwoSteps * g.η := by rwa [div_le_iff₀ hBetaPos] at h1
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h2
  have hExpNegLeEps : Real.exp (-(kl * g.η)) ≤ ε := by
    have h1 : Real.log ε⁻¹ / g.η ≤ kl := by rw [hS.kl_eq]; exact Nat.le_ceil _
    have h2 : Real.log ε⁻¹ ≤ kl * g.η := by rwa [div_le_iff₀ hBetaPos] at h1
    rw [Real.log_inv] at h2
    calc Real.exp (-(kl * g.η)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε0
  have hExpIndexAdd : Real.exp (((i₀ + logTwoSteps : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (logTwoSteps * g.η) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have hExpIndexSub : Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by
    rw [← Real.exp_add, Nat.cast_sub hS.kl_le_start]; ring_nf
  have hFiveVarpiLeUpper : ((5 * ϖ : ℝ≥0) : ℝ) ≤ g.β * Real.exp (((i₀ + logTwoSteps : ℕ) : ℝ) * g.η) := by
    rw [hFiveWeightEq, hExpIndexAdd]
    have h := mul_le_mul_of_nonneg_left hTwoLeExp (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc 2 * (g.β * Real.exp (i₀ * g.η)) = g.β * Real.exp (i₀ * g.η) * 2 := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * Real.exp (logTwoSteps * g.η) := h
      _ = g.β * (Real.exp (i₀ * g.η) * Real.exp (logTwoSteps * g.η)) := by ring
  have hLowerLeEpsScale : g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) ≤ ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ) := by
    rw [hFiveWeightEq, hExpIndexSub]
    have h := mul_le_mul_of_nonneg_left hExpNegLeEps (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc g.β * (Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)))
        = g.β * Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * ε := h
      _ = ε / 2 * (2 * (g.β * Real.exp (i₀ * g.η))) := by ring
  have hsub : Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) ((5 * ϖ : ℝ≥0) : ℝ) ⊆ scaleWindow g i₀ kl logTwoSteps := by
    rintro μ ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt hLowerLeEpsScale h1, h2.trans hFiveVarpiLeUpper⟩
  have hUpperLeBetaT : g.β * Real.exp (((i₀ + logTwoSteps : ℕ) : ℝ) * g.η) ≤ g.β * sc.T := by
    have hK : ((i₀ + logTwoSteps : ℕ) : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS.indexLe) hBetaPos.le
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hK).trans hE.width_params_exist.2.2.1) hEtaPos.le
  have hOneLtShiftedGrid : 1 < g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) := by
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((i₀ - kl : ℕ) : ℝ) * g.η)
    have := le_mul_of_one_le_right hEtaPos.le h
    linarith
  have hmeas : MeasurableSet (scaleWindow g i₀ kl logTwoSteps) := by unfold scaleWindow; exact measurableSet_Ioc
  have hhi : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (((5 * ϖ : ℝ≥0) : ℝ) / 2) ((5 * ϖ : ℝ≥0) : ℝ) →
      (i : ℕ) + j < m → 1 ≤ WindowRefinementStep.windowTable g m i₀ kl logTwoSteps i j μ := by
    rintro i j μ ⟨h1, h2⟩ hij
    refine WindowRefinementStep.one_le_windowTable_upper g ⟨?_, h2.trans hFiveVarpiLeUpper⟩ hij
    rw [hFiveWeightEq] at h1
    linarith
  have hIntervalControl : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      μ ∈ Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) (((5 * ϖ : ℝ≥0) : ℝ) / 2) →
      j < m → 1 ≤ WindowRefinementStep.windowTable g m i₀ kl logTwoSteps i j μ := by
    rintro i j μ ⟨h1, h2⟩ hj
    refine WindowRefinementStep.one_le_windowTable_lower g ⟨lt_of_le_of_lt hLowerLeEpsScale h1, ?_⟩ hj
    rw [hFiveWeightEq] at h2
    linarith
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hs' hj') (by norm_num) ?_
  rintro P hP ⟨hPs, hPCondition⟩
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  obtain ⟨hLoLeP, hPLeHi⟩ := sc.bounded2 P hP
  have hLoLeCastP : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hLoLeP
  have hMLtP : m < (P : ℕ) := by
    have : (m : ℝ) < ((P : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hEpsPrimeBound : 20 / (ε / 2) < ((P : ℕ) : ℝ) := by
    have e : 20 / (ε / 2) = 40 * ε⁻¹ := by field_simp; ring
    rw [e]
    have := hS.epsInvLe
    linarith
  have hGridSubset : scaleWindow g i₀ kl logTwoSteps ⊆ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) := by
    rw [w.uniform_zilber_pink_of_reduction.1 (P : ℕ)]
    rintro μ ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hQCoordPos : ∀ α : CoordIndex2 κ m, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : CoordIndex2 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q' α.2 := by
    intro α
    have hh := (J' α).hat
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeHi _
    linarith
  obtain ⟨E, hESpec, hEFamilySpec⟩ := exists_reduction_close (q := fun α : CoordIndex2 κ m => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q' α.2 :=
        calc ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 10 * Q' α.2 := h1
          _ ≤ 1 * Q' α.2 := mul_le_mul_of_nonneg_right (by linarith [hτ1, sc.tauPos]) (hQCoordPos α).le
          _ = Q' α.2 := one_mul _
      exact_mod_cast h2)
  have hEApproximation : Bounds5 sc.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨hESpec, fun α => (hEFamilySpec α).trans ?_⟩
    rw [div_le_iff₀ (hQCoordPos α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc.tauPos.le (hQCoordPos α).le
    linarith
  have hECurriedNondegenerate : Uniform2 (fun o (k : Fin κ) (i : Fin (m + 1)) => E (k, i) o) :=
    Locality.nondegenerate_comp_equiv hEApproximation.1 (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hxs := hPs h7 (fun o k i => E (k, i) o) hEApproximation
  have hxj := hPCondition h7 (fun o k i => E (k, i) o) hEApproximation
  obtain ⟨hfix, hx'⟩ := WindowRefinementStep.le_gram_cut_out_box_sum (w.sys P h7) w.uniform_zilber_pink_of_reduction h7 hMLtP sc.one_le_n hmn hECurriedNondegenerate hOneLeFiveVarpi hmeas hGridSubset
  have hHalfEpsApplied := gram_lower_bound_of_binary_table (w.sys P h7) w.uniform_zilber_pink_of_reduction h7 hMLtP sc.one_le_n hmn hECurriedNondegenerate (ε := ε / 2) (by linarith)
    (by linarith [hS.epsBound]) hEpsPrimeBound hOneLeFiveVarpi hmeas hsub hGridSubset (WindowRefinementStep.windowTable_decreasing g hmn i₀ kl logTwoSteps)
    (WindowRefinementStep.windowTable_eq_zero_or_one g m i₀ kl logTwoSteps) hhi hIntervalControl hfix hx'
  have hna : norm2 (w.A.restrictValue P ((windowFamily (κ := κ) ϖ R' K).Y B)) ≤ Θ ^ thetaExponent := by rw [ArithmeticModel.norm_reduce]; exact hnx
  have hnb : norm2 (w.A.restrictValue P ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y B)) ≤ Θ ^ thetaExponent := by
    rw [ArithmeticModel.norm_reduce]; exact hny
  have hfin := gram_lower_bound_of_near_image (w.core P).shiftIncrement (fun u v => ((w.core P).gram_norm_pushforward u v).1) hVarpiPos
    (L := 5 * κ * (tetrahedralNumber m : ℝ) * (indicatorWeight - ε / 2)) (by
      refine le_of_eq_of_le ?_ hHalfEpsApplied
      push_cast
      ring) hxs hxj hna hnb
  calc 5 * κ * (tetrahedralNumber m : ℝ) * (indicatorWeight - ε / 2) - 1 / 2
      ≤ 5 * κ * (tetrahedralNumber m : ℝ) * (indicatorWeight - ε / 2) -
          (PrimePowerApproximation.lowDigitSum sc 4 * Θ ^ thetaExponent + (Θ ^ thetaExponent + PrimePowerApproximation.lowDigitSum sc 4) * PrimePowerApproximation.lowDigitSum sc 4) := by linarith [hDigitErrorLeHalf]
    _ ≤ _ := hfin

end ZetaTheory.Filter.WindowFamilyStackFilter
