/- Reading edition
Shows the low digit sum grows eightfold from index three to four for large T, and combines
this with band approximants to obtain a window refinement step at compatible rescaled
parameters.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.K.KappaFoldGramLowerBound
public import P.Zeta.P.ProfileControlledApproxEstimate
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.P.ParameterBoundsAndDescentStep
public import P.Zeta.W.WindowSumStabilityUnderErrors
public import P.Zeta.W.WindowTermReductionAndScaling
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.D.DenseCorePushforwardTransport
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowRefinementStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Filter.WindowStability

theorem eight_lowDigitSum_three_le_four {sc : InfiniteDepthScaling} (hT : (100 : ℝ) ^ 100 ≤ sc.T) : 8 * PrimePowerApproximation.lowDigitSum sc 3 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  have hTPos2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h3 : PrimePowerApproximation.lowDigitSum sc 3 = PrimePowerApproximation.lowDigitSum sc 4 ^ 3 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_mul_natCast hTPos2.le]
    norm_num
  have h4 : PrimePowerApproximation.lowDigitSum sc 4 ≤ 1 / 3 := by
    have h1 : ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) ≤ sc.T ^ ((1 : ℝ) / 81) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (3 : ℝ) ≤ ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ≤ 100 := by norm_num
        _ = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : -((1 / 3 : ℝ) ^ 4) = -((1 : ℝ) / 81) := by norm_num
    unfold PrimePowerApproximation.lowDigitSum
    rw [e, Real.rpow_neg hTPos2.le]
    calc (sc.T ^ ((1 : ℝ) / 81))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 1 / 3 := by norm_num
  have h0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := errNonneg sc 4
  rw [h3]
  nlinarith [mul_nonneg h0 h0]

theorem parameter_upper_bound (s : InfiniteDepthScaling) (ht : PrimePowerApproximation.isAdmissible2 s) : s.τ ≤ s.T⁻¹ ^ 80 := by
  have hTPos : 0 < s.T := by linarith [s.hundred_le_T]
  have hOneLeT : 1 ≤ s.T := by linarith [s.hundred_le_T]
  have hNegTwentyPowEqInv : s.T ^ (-20 : ℝ) = (s.T ^ 20)⁻¹ := by rw [Real.rpow_neg hTPos.le]; norm_cast
  have he : s.e ≤ (s.T ^ 20)⁻¹ := hNegTwentyPowEqInv ▸ ht.2.2
  have hq : s.e / s.T ≤ s.T⁻¹ ^ 21 := by
    calc s.e / s.T = s.e * s.T⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s.T ^ 20)⁻¹ * s.T⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.2 hTPos.le)
      _ = s.T⁻¹ ^ 21 := by rw [← inv_pow]; ring
  have hInvTNonneg : 0 ≤ s.T⁻¹ := inv_nonneg.2 hTPos.le
  have hInvTLeOne : s.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT
  calc s.τ ≤ (s.e / s.T) ^ 4 := s.tauBound2
    _ ≤ (s.T⁻¹ ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg s.tPowInvPos.le hTPos.le) hq 4
    _ = s.T⁻¹ ^ 84 := by rw [← pow_mul]
    _ ≤ s.T⁻¹ ^ 80 := pow_le_pow_of_le_one hInvTNonneg hInvTLeOne (by norm_num)

theorem exists_window_refinement_step (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : InfiniteDepthScaling, ScaleBounds7 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], isModuliDominated ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : SampleDomain → ResidueBox (κ := κ) Q', Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 4) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : SampleDomain → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        Bounds5 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.restrictValue P ((windowFamily (κ := κ) ϖ R' K).Y B))
          ((w.core P).shiftIncrement (ϖ⁻¹ • AuxiliaryTheory.PrimeCoordinates.cut2 (w.core P).W' (5 * ϖ * m)
            (scaledWindowFibreSum (w.sys P h7) (5 * ϖ) (scaleWindow g i₀ kl logTwoSteps) Z))) ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  obtain ⟨filterParameter, ch, hFormula⟩ := ZetaTheory.Filter.exists_controlled_approx_of_profile
  obtain ⟨stepParameter, cr, hrc⟩ := exists_constants_band_descent hH
  obtain ⟨cs, hSwap⟩ := exists_const_dist_windowSum_le
  refine ⟨stepParameter, ch + cr + cs + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS R' hR1 hSqBound sc' hEPrime hω hT hG hn Q' _ hQPrimeCondition hLogLt K B hB
  subst hn
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : ∀ c', c' ≤ ch + cr + cs + 100 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneLeTheta h).trans hS.baseLe2
  have hTPowLeBeta : sc.T ^ (ch + cr + cs + 100) ≤ g.β := hE.width_params_exist.2.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := hE.one_le_beta_mul_T
  have hNPrimeLeTheta : ((sc'.n : ℕ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.mLeR).trans hS.r_le
  have hmn : sc'.n ≤ sc.n := hS.mLeR.trans hS.r_le_n
  have hEtaPos := g.etaPos
  have hBetaPos := g.betaPos
  have hOneLeExp : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hExpIndexLeT : Real.exp (i₀ * g.η) ≤ sc.T := by
    have hK : (i₀ : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right i₀ logTwoSteps).trans hS.indexLe) hEtaPos.le
    exact (Real.exp_le_exp.mpr hK).trans hE.width_params_exist.2.2.1
  have hTLeVarpi : sc.T ≤ ϖ := by
    rw [hS.varpiEq]
    have h2 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ hOneLeT2 (by omega)).trans hTPowLeBeta
    have h3 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right hBetaPos.le hOneLeExp
    nlinarith
  have hVarpiLeBetaMulT : (ϖ : ℝ) ≤ g.β * sc.T := by
    rw [hS.varpiEq]
    have := mul_le_mul_of_nonneg_left hExpIndexLeT hBetaPos.le
    nlinarith
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hVarpiNeZero : ϖ ≠ 0 := fun h => by rw [h] at hVarpiPos; simp at hVarpiPos
  have hFormulaAtPrimeScale := hFormula w sc' g (hEPrime.mono (by omega)) Θ hHundredLeTheta (by rw [hT]; exact hThetaPowLeT ch (by omega)) κ sc'.n
    hS.one_le_m3 hNPrimeLeTheta hS.kappaLe ϖ R' (by rw [hT]; exact hTLeVarpi) (by rw [hT]; exact hVarpiLeBetaMulT) (by rw [hG]; exact hR1)
    (by rw [hG]; exact hSqBound) Q' (by rw [hT]; exact hQPrimeCondition.mono (pow_le_pow_right₀ hOneLeBetaMulT (by omega)))
    (by rw [hT]; exact hLogLt) _ K B hB
  have hStepAtPrimeN := hrc w sc g (hE.mono (by omega)) ε Θ r κ sc'.n N ϖ i₀ kl logTwoSteps (hS.mono le_rfl (by omega))
    R' hR1 hSqBound sc' (hEPrime.mono (by omega)) hω hT hG rfl Q' (hQPrimeCondition.mono (pow_le_pow_right₀ hOneLeBetaMulT (by omega))) hLogLt K B hB
  rw [hω] at hFormulaAtPrimeScale
  have hLowDigitSumEq : PrimePowerApproximation.lowDigitSum sc' 3 = PrimePowerApproximation.lowDigitSum sc 3 := by unfold PrimePowerApproximation.lowDigitSum; rw [hT]
  have hLargeTConsequence := eight_lowDigitSum_three_le_four (le_trans (pow_le_pow_left₀ (by norm_num) hHundredLeTheta 100) (hThetaPowLeT 100 (by omega)))
  have hτ : sc.τ ≤ sc.T⁻¹ ^ 80 := parameter_upper_bound sc hE.prime_power_scale_of_bounds
  have hτ' : sc'.τ ≤ sc.T⁻¹ ^ 80 := by rw [← hT]; exact parameter_upper_bound sc' hEPrime.prime_power_scale_of_bounds
  have hmeas : MeasurableSet (scaleWindow g i₀ kl logTwoSteps) := by unfold scaleWindow; exact measurableSet_Ioc
  have hTauPrimeLeOne : sc'.τ ≤ 1 := hτ'.trans (pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hOneLeT2))
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hFormulaAtPrimeScale hStepAtPrimeN) (by norm_num) ?_
  rintro P hP ⟨hPs, hPSecondCondition⟩ h7 Z hZConditions
  obtain ⟨-, hPLeY⟩ := sc.bounded2 P hP
  have hPLeYPrime : ((P : ℕ) : ℝ) ≤ sc'.Y := by
    have hw := sc'.bounded2
    rw [hω] at hw
    exact (hw P hP).2
  have hQPrimePos : ∀ α : CoordIndex2 κ sc'.n, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : CoordIndex2 κ sc'.n, ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.τ / 10 * Q' α.2 := by
    intro α
    have hh := (K α.2).hat
    have : ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.Y ^ sc'.n := pow_le_pow_left₀ (by positivity) hPLeYPrime _
    linarith
  obtain ⟨E, hENondeg, hERelation⟩ := exists_reduction_close (q := fun α : CoordIndex2 κ sc'.n => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc'.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc'.n ≤ Q' α.2 := by nlinarith [hQPrimePos α, sc'.tauPos]
      exact_mod_cast h2)
  have hEBounds : Bounds5 sc'.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨hENondeg, fun α => (hERelation α).trans ?_⟩
    rw [div_le_iff₀ (hQPrimePos α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc'.tauPos.le (hQPrimePos α).le
    linarith
  have hCurriedENondeg : Uniform2 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) :=
    Locality.nondegenerate_comp_equiv hEBounds.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc'.n)))
  have hZNondeg : Uniform2 Z :=
    Locality.nondegenerate_comp_equiv hZConditions.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hNPrimeLogPLeTPow : ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
    have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
    have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPLeY
    have hmn' : ((sc'.n : ℕ) : ℝ) ≤ (sc.n : ℝ) := by exact_mod_cast hmn
    have hNNonneg : (0 : ℝ) ≤ sc.n := by positivity
    calc ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmn' hLogPNonneg
      _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left hLogPLeLogY hNNonneg
      _ ≤ _ := hE.prime_power_scale_of_bounds.2.1
  set mapX := scaledWindowFibreSum (w.sys P h7) (5 * ϖ) (scaleWindow g i₀ kl logTwoSteps)
    (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) with hXE
  set mappedX2 := scaledWindowFibreSum (w.sys P h7) (5 * ϖ) (scaleWindow g i₀ kl logTwoSteps) Z with hXZ
  have hMappedXEq : mappedX2 = scaledWindowFibreSum (w.sys P h7) (5 * ϖ) (scaleWindow g i₀ kl logTwoSteps)
      (fun ω k i => reduce2 (P : ℕ) sc'.n (Z ω k i)) :=
    windowFibreSum_reduce (w.sys P h7) hmn (5 * ϖ) hmeas hZNondeg
  have hZBounds : Bounds5 sc.τ (fun α ω => reduce2 (P : ℕ) sc'.n (Z ω α.1 α.2)) (fun α o => ((B o α).val : ℤ)) :=
    bounds_of_reduce hmn hZConditions
  have hSwapAtP := hSwap w sc Θ hHundredLeTheta (hThetaPowLeT cs (by omega)) hE.prime_power_scale_of_bounds κ sc'.n hS.one_le_m3 hNPrimeLeTheta hS.kappaLe P h7 hNPrimeLogPLeTPow ϖ
    (by exact_mod_cast hVarpiPos) _ hmeas sc.τ sc'.τ hτ hτ' _ _ _ hZBounds hEBounds
  have hEMappedXRelation : Invariant2 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) mapX :=
    fixedByStabilizer_windowFibreSum (w.sys P h7) (5 * ϖ) hmeas hCurriedENondeg le_rfl
  have hZFixed : Invariant2 Z mappedX2 := fixedByStabilizer_windowFibreSum (w.sys P h7) (5 * ϖ) hmeas hZNondeg hmn
  have hScaledFixed3 : FixedByFiniteCoordStabilizer (ϖ⁻¹ • mapX) := ((stabilizer_fixed_closed_subcone _).1.smul _ _ hEMappedXRelation).fixed_by_finite_coord_stabilizer hCurriedENondeg.1
  have hScaledZFixed : FixedByFiniteCoordStabilizer (ϖ⁻¹ • mappedX2) := ((stabilizer_fixed_closed_subcone _).1.smul _ _ hZFixed).fixed_by_finite_coord_stabilizer hZNondeg.1
  have hInvVarpiSmulCut : ϖ⁻¹ • cut2 (w.core P).W' (5 * ϖ * (sc'.n : ℝ≥0)) mappedX2 =
      cut2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • mappedX2) := by
    rw [← cutOut_smul_comm hZNondeg hZFixed]
    congr 1
    rw [mul_comm 5 ϖ, mul_assoc, ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ hVarpiNeZero, one_mul]
  have hScaledMapEstimate := fibreInterp_eq_windowFibreSum (w.sys P h7) ϖ hmeas hCurriedENondeg
  have hReducedShiftDistBound : dist (w.A.restrictValue P ((combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v).Y B)) ((w.core P).shiftIncrement (ϖ⁻¹ • mapX)) ≤
      PrimePowerApproximation.lowDigitSum sc 3 := by
    rw [← hLowDigitSumEq, hXE, ← hScaledMapEstimate]
    exact hPs h7 E hEBounds
  have hc1 := hPSecondCondition (ϖ⁻¹ • mapX) hScaledFixed3
  have hCutShiftDistBound : dist ((w.core P).shiftIncrement (cut2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • mapX)))
      ((w.core P).shiftIncrement (cut2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • mappedX2))) ≤ dist (ϖ⁻¹ • mapX) (ϖ⁻¹ • mappedX2) := by
    rw [(w.core P).isometry_pushforward.dist_eq]
    exact dist_weight_cut_le hScaledFixed3 hScaledZFixed _
  have hc3 : dist (ϖ⁻¹ • mapX) (ϖ⁻¹ • mappedX2) ≤ PrimePowerApproximation.lowDigitSum sc 4 / 2 := by
    rw [dist_comm, hMappedXEq]
    exact hSwapAtP
  rw [hInvVarpiSmulCut]
  have hDistTriangle := dist_triangle (w.A.restrictValue P ((windowFamily (κ := κ) ϖ R' K).Y B))
    ((w.core P).shiftIncrement (cut2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • mapX)))
    ((w.core P).shiftIncrement (cut2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • mappedX2)))
  have h0 := errNonneg sc 3
  linarith

end ZetaTheory.Filter.WindowRefinementStep
