/- Reading edition
Collects elementary power estimates, a weight bound and low-digit ordering, then lifts box
approximants with dyadic moduli 2^k through a cone construction to a lift relation.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.F.FilterModularShiftDomination
public import P.Zeta.B.BandApproximantControlledEstimate
public import P.Zeta.S.StackedFamilyFilteredBounds
public import P.Zeta.F.FoldAndEncodingBoundedApproximation
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.DyadicLifting

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem mul_pow_le_of_exponent_le {x radius9 q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : radius9 * x ^ b ≤ q) : radius9 * x ^ a ≤ q := by
  rcases le_total 0 radius9 with hR | hR
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) hR) h
  · have := pow_nonneg (zero_le_one.trans hx) a
    nlinarith

theorem admissible_zero_one_two : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem pow_five_le_rpow_of_large {Θ T : ℝ} {c : ℕ} (hΘ : 100 ≤ Θ) (hc : 10000 ≤ c) (hT : Θ ^ c ≤ T) :
    Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : (Θ ^ 5) ^ (2000 : ℕ) ≤ T := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneLeTheta10 (by omega)) hT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
  convert h2 using 2; norm_num

theorem cubic_product_le_pow_five2 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ hOneLeTheta10 (show 1 ≤ 4 by norm_num)
  have h2 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ hOneLeTheta10 (by norm_num)
  have h3 : Θ ^ 3 ≤ Θ ^ 4 := pow_le_pow_right₀ hOneLeTheta10 (by norm_num)
  have h4 : 4 * Θ ^ 4 ≤ Θ ^ 5 := by
    have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
    rw [e]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 4]
  have e : Θ * (Θ + 1) * (1 + Θ ^ 2) = Θ ^ 4 + Θ ^ 3 + Θ ^ 2 + Θ := by ring
  rw [e]; linarith

theorem weight_le_four (v : IntegralProjectivePoint) : (nodeWeight v : ℝ) ≤ 4 := by
  cases v <;> norm_num [nodeWeight]

theorem lowDigitSum_two_five_bounds (sc : InfiniteDepthScaling) (hT : (2 : ℝ) ^ 243 ≤ sc.T) :
    20 * PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 5 ∧ 100 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T ^ ((1 : ℝ) / 243) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.rpow_nonneg hTPos.le _
  have hXPowEqT : x ^ 243 = sc.T := by
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 243, ← Real.rpow_mul hTPos.le]; norm_num
  have hx2 : 2 ≤ x := by
    rcases lt_or_ge x 2 with hlt | h2
    · have h := pow_lt_pow_left₀ hlt hx0 (by norm_num : (243 : ℕ) ≠ 0)
      rw [hXPowEqT] at h; linarith
    · exact h2
  have hXPos : 0 < x := by linarith
  have hLowDigitSumEqInvX : PrimePowerApproximation.lowDigitSum sc 5 = x⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [hx, ← Real.rpow_neg_one, ← Real.rpow_mul hTPos.le]; congr 1; norm_num
  have e2 : PrimePowerApproximation.lowDigitSum sc 2 = (x ^ 27)⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 27, ← Real.rpow_mul hTPos.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul hTPos.le]; congr 1; norm_num
  constructor
  · rw [hLowDigitSumEqInvX, e2, ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) hXPos]
    have hTwoPowLeXPow : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx2 26
    have e : x ^ 27 = x * x ^ 26 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left hTwoPowLeXPow hx0]
  · rw [hLowDigitSumEqInvX, ← hXPowEqT, div_le_iff₀ (by positivity)]
    have e : x ^ 243 = x * x ^ 242 := by ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ hXPos.ne', one_mul]
    have hPowLower4 : (2 : ℝ) ^ 242 ≤ x ^ 242 := pow_le_pow_left₀ (by norm_num) hx2 242
    have hConstLeHundredPow : (100 : ℝ) ≤ 2 ^ 242 := by norm_num
    linarith

theorem exists_radius_bounds {ϖ T G : ℝ} (hϖ : 1 ≤ ϖ) (hT : 1 ≤ T) (hG : 10 * ϖ * T ≤ G) :
    ∃ R' : ℕ, ϖ * G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ G ^ 4 := by
  refine ⟨⌈ϖ * G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hVarpiPos : (0 : ℝ) ≤ 10 * ϖ := by linarith
  have hTenVarpiLeG : 10 * ϖ ≤ G := by
    have := mul_le_mul_of_nonneg_left hT hVarpiPos
    linarith
  have hTenLeG : (10 : ℝ) ≤ G := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ϖ * G ^ 2 by positivity)
  have a1 : 10 * (ϖ * G ^ 2) ≤ G ^ 3 :=
    calc 10 * (ϖ * G ^ 2) = (10 * ϖ) * G ^ 2 := by ring
      _ ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right hTenVarpiLeG (sq_nonneg G)
      _ = G ^ 3 := by ring
  have a2 : (1000 : ℝ) ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hTenLeG 3
    norm_num at this
    linarith
  have a3 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end ZetaTheory.Filter.DyadicLifting

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter.DyadicLifting

set_option maxHeartbeats 800000 in
theorem dyadic_cone_lift_le (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : InfiniteDepthScaling) (g' : ExtendedGridPoint), ScaleBounds7 c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, isModuliDominated ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, radius9 * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
    ∀ J : ∀ i, w.VanishingWeights sc' (2 ^ k i) (ZeroEstimates.Cone.prefixProfile sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
      Le (shiftModVector (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData))
        (simplexFamily (w := w) 𝓔 N ϖ R) (20 * PrimePowerApproximation.lowDigitSum sc' 5) := by
  obtain ⟨ch, hh⟩ := shiftModVector_le_at_node
  obtain ⟨cs, hs⟩ := FilteredShiftedBounds.exists_filtered_shifted_family
  obtain ⟨_, cn, hn⟩ := exists_controlled_approx_of_band hH
  refine ⟨8, ch + cs + cn + 10300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hSizeAux 𝓔 hinj radius9 hAbsBound hLogBound R hR1 _ sc' g' hEPrime _ hTPrimeEqT _ hβ' _ _ k hF hQAux
    hEach4 _ J
  generalize hc : ch + cs + cn + 10300 = c at *
  have hΘ : (100 : ℝ) ≤ Θ := hSizeAux.theta_ge_hundred
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hSizeAux.baseLe2
  have hThetaPowLeTPrime : Θ ^ c ≤ sc'.T := by rw [hTPrimeEqT]; exact hThetaPowLeT
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hE.width_params_exist.2.2.2.1
  have hOneLeExpIZeroEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos.le; positivity)
  have hTwoFifthsBetaLeVarpi : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hSizeAux.varpiEq]
    have := mul_le_mul_of_nonneg_left hOneLeExpIZeroEta (by linarith [g.betaPos] : (0 : ℝ) ≤ 2 / 5 * g.β)
    linarith
  have hTSqLeTPow : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT2 (by omega)
  have hVarpiPos : 0 < (ϖ : ℝ) := by linarith [g.betaPos]
  have hVarpiPosNN : (0 : ℝ≥0) < ϖ := by exact_mod_cast hVarpiPos
  have hTLeVarpi : sc.T ≤ ϖ := by
    have hConstLeHundredPow : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.hundred_le_T]
    linarith
  have hTPrimeLeVarpi : sc'.T ≤ ϖ := by rw [hTPrimeEqT]; exact hTLeVarpi
  have hOneLeTPrime : (1 : ℝ) ≤ sc'.T := by rw [hTPrimeEqT]; exact hOneLeT2
  have hm1 : 1 ≤ m := hSizeAux.one_le_m3
  have hMLeTheta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hSizeAux.mLeR) hSizeAux.r_le
  have hKappaLeTheta : (κ : ℝ) ≤ Θ := hSizeAux.kappaLe
  have hOneLeVarpi : (1 : ℝ) ≤ ϖ := le_trans hOneLeT2 hTLeVarpi
  have hOneLeBetaPrimeTPrime : 1 ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul hOneLeVarpi hOneLeTPrime zero_le_one (by linarith)
    linarith
  have hVarpiLeBetaPrimeT : (ϖ : ℝ) ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul_of_nonneg_left hOneLeTPrime hVarpiPos.le
    linarith
  have hLogTwoPowLe : ∀ i, Real.log (((2 ^ k i : ℕ)) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i; rw [hTPrimeEqT]; push_cast; exact hQAux i
  have hQR : ∀ i, radius9 * (g'.β * sc'.T) ^ c ≤ (((2 ^ k i : ℕ)) : ℝ) := by
    intro i; push_cast; exact hEach4 i
  have hIndexedLe : ∀ i : Fin 3, Le (shiftModVector (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) (1 : ℤ))
      (StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) J (nodeChoices i)))
      (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N))) (4 * PrimePowerApproximation.lowDigitSum sc' 5) := by
    intro i
    have hIndexCases : nodeChoices i = some (-1) ∨ nodeChoices i = some (-2) ∨ nodeChoices i = none := by
      fin_cases i <;> simp [nodeChoices]
    have hKappaMulLogBound : (κ : ℝ) * (m + 1) * (1 + Real.log radius9) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
      have h5 := pow_five_le_rpow_of_large (c := c) hΘ (by omega) hThetaPowLeTPrime
      have hKappaMulSuccNonneg : (0 : ℝ) ≤ κ * (m + 1) := by positivity
      have hA : (κ : ℝ) * (m + 1) * (1 + Real.log radius9) ≤ (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hKappaMulSuccNonneg
      have hB : (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hKappaLeTheta (by linarith) (by positivity) (by linarith)
      linarith [cubic_product_le_pow_five2 hΘ]
    have hb : |((1 : ℤ) : ℝ)| * radius9 * (g'.β * sc'.T) ^ ch ≤ (((2 ^ k (Fin.last m) : ℕ)) : ℝ) := by
      rw [Int.cast_one, abs_one, one_mul]
      exact mul_pow_le_of_exponent_le hOneLeBetaPrimeTPrime (Nat.cast_nonneg _) (by omega) (hQR _)
    have h := hh w sc' g' (hEPrime.mono (by omega)) 𝓔 radius9 hAbsBound hKappaMulLogBound (fun i => 2 ^ k i)
      (hF.mono (pow_le_pow_right₀ hOneLeBetaPrimeTPrime (by omega))) hLogTwoPowLe 1 hb sc'.n
      (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))) J (nodeChoices i) hIndexCases
    exact TransferCertificate.le_mono_error2 (TransferCertificate.le_smul h (nodeWeight (nodeChoices i)))
      (mul_le_mul_of_nonneg_right (weight_le_four _) (errNonneg sc' 5))
  have hBetaPrimeTPrimeLeGPrime : g'.β * sc'.T ≤ sc'.G := le_trans (le_self_pow₀ hOneLeBetaPrimeTPrime (by omega)) hEPrime.hundred_le_lam
  rw [hβ'] at hBetaPrimeTPrimeLeGPrime
  obtain ⟨R', hRPrimeLower, hRPrimeUpper⟩ := exists_radius_bounds hOneLeVarpi hOneLeTPrime hBetaPrimeTPrimeLeGPrime
  have hSmulCond : ∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) J (nodeChoices i)))
      (R' / ϖ) (PrimePowerApproximation.lowDigitSum sc' 2) := fun i =>
    hs w sc' g' (hEPrime.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ hOneLeTheta10 (by omega)) hThetaPowLeTPrime) κ m hm1 hMLeTheta hKappaLeTheta
      ϖ R' hTPrimeLeVarpi hRPrimeLower (fun i => 2 ^ k i) _ J (nodeChoices i)
  have hyR : ∀ i : Fin 3, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N)))
      (R / ϖ) (PrimePowerApproximation.lowDigitSum sc' 2) := fun i =>
    ImportedBelow.approx_bounded_of_param_bounds (c := c) (by omega) hSizeAux hinj hAbsBound hLogBound hR1 hVarpiPos hTPrimeEqT (nodeChoices i)
  have hCombinedEstimate := TransferCertificate.saturated_le_of_le three_injective admissible_zero_one_two (by norm_num) hVarpiPosNN hIndexedLe hSmulCond hyR
  have h3 := TransferCertificate.le_smul hCombinedEstimate 3
  have hPrimeScaleResult := hn w sc' g' (hEPrime.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ hOneLeTheta10 (by omega)) hThetaPowLeTPrime)
    κ m hm1 hMLeTheta hKappaLeTheta ϖ R' hTPrimeLeVarpi hVarpiLeBetaPrimeT hRPrimeLower hRPrimeUpper (fun i => 2 ^ k i)
    (hF.mono (pow_le_pow_right₀ hOneLeBetaPrimeTPrime (by omega))) hLogTwoPowLe (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η)))
    measurableSet_Ioc (by rw [hβ']; exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) J
  have hCastFiveMul : ((5 * m : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) := by push_cast; ring
  rw [hCastFiveMul] at hPrimeScaleResult
  have hfin := TransferCertificate.le_of_close_left h3 hPrimeScaleResult
  refine TransferCertificate.le_mono_error2 hfin ?_
  have hTwoPowLeTPrime : (2 : ℝ) ^ 243 ≤ sc'.T :=
    calc (2 : ℝ) ^ 243 ≤ Θ ^ 243 := pow_le_pow_left₀ (by norm_num) (by linarith) 243
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta10 (by omega)
      _ ≤ sc'.T := hThetaPowLeTPrime
  obtain ⟨a, b⟩ := lowDigitSum_two_five_bounds sc' hTwoPowLeTPrime
  have hScaledErrorMono := low_digit_sum_le_succ sc' 4
  have hConstLeHundredPow : 100 / (ϖ : ℝ) ≤ 100 / sc'.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) hTPrimeLeVarpi
  push_cast
  linarith

end ZetaTheory.Filter
