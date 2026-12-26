/- Reading edition
Proves numeric scale bounds for Θ⁴⁰ ≤ T ≤ G, a stack bound for families indexed by grid
points, and a band-approximant-based filtering estimate for window families at rescaled
parameters.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import P.Zeta.T.TruncatedFilterArithmetic
public import P.Zeta.W.WindowStackNormBounds
public import P.Zeta.W.WeightedPathApproximationBounds
public import P.Zeta.W.WindowIndicatorFamilyProperties
public import P.Zeta.F.FilterParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowFamilyStackFilter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

set_option maxHeartbeats 800000 in
theorem numeric_scale_bounds {Θ T G N : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 40 ≤ T) (hTLeG : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * Θ ^ 2) :
    2 * (N * (1 * G + 2)) ≤ G ^ 2 ∧
      N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ G ^ 2 ∧
      20 * N * (1 * T⁻¹) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hThetaSqPos : (0 : ℝ) < Θ ^ 2 := by positivity
  have hThetaPowProduct : Θ ^ 20 * Θ ^ 20 = Θ ^ 40 := by ring
  have hMillionLeThetaCube : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 3
    norm_num at this ⊢; linarith
  have h7 : Θ ^ 7 ≤ Θ ^ 20 := pow_le_pow_right₀ hOneLeTheta10 (by norm_num)
  have hThetaFiveSeven : Θ ^ 2 * Θ ^ 3 ≤ Θ ^ 7 := by
    have : Θ ^ 2 * Θ ^ 3 = Θ ^ 5 := by ring
    rw [this]; exact pow_le_pow_right₀ hOneLeTheta10 (by norm_num)
  have hThetaSevenEq : Θ ^ 4 * Θ ^ 3 = Θ ^ 7 := by ring
  have hThetaTwentyForty : Θ ^ 20 ≤ Θ ^ 40 := pow_le_pow_right₀ hOneLeTheta10 (by norm_num)
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hGPos8 : 0 < G := lt_of_lt_of_le hTPos4 hTLeG
  have hsq : ∀ X : ℝ, Θ ^ 40 ≤ X → Θ ^ 20 ≤ Real.sqrt X := by
    intro X hX
    have h1 : Real.sqrt ((Θ ^ 20) ^ 2) = Θ ^ 20 := Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set s := Real.sqrt G with hsDef
  have hss : s * s = G := Real.mul_self_sqrt hGPos8.le
  have hs : Θ ^ 20 ≤ s := hsq G (hT.trans hTLeG)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hNBound20 : N ≤ Θ ^ 20 / 1000 := by nlinarith
  have h12 : 2 * (N * (1 * G + 2)) ≤ G ^ 2 := by
    have hThetaPowTwentyLeG : Θ ^ 20 ≤ G := by nlinarith
    have : 4 * N ≤ G := by nlinarith
    nlinarith
  refine ⟨h12, ?_, ?_⟩
  ·
    have hLogArgPos : 0 < 2 * (N * (1 * G + 2)) / (1 * T⁻¹) := by positivity
    have hX : 2 * (N * (1 * G + 2)) / (1 * T⁻¹) ≤ G ^ 3 := by
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      calc 2 * (N * (1 * G + 2)) * T ≤ G ^ 2 * G :=
            mul_le_mul h12 hTLeG hTPos4.le (by positivity)
        _ = G ^ 3 := by ring
    have hLogSLeS : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have hLogGEqTwiceLogS : Real.log G = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have hL : Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ 6 * s := by
      calc _ ≤ Real.log (G ^ 3) := Real.log_le_log hLogArgPos hX
        _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
        _ ≤ 6 * s := by rw [hLogGEqTwiceLogS]; linarith
    have hLNonneg5 : 0 ≤ Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) := by
      apply Real.log_nonneg
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      have : (1 : ℝ) ≤ 2 * (N * (1 * G + 2)) := by nlinarith
      nlinarith
    have hN2 : N ^ 2 ≤ 9 * Θ ^ 4 := by nlinarith
    have hTenPowEightLeThetaPowFour : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4
      norm_num at this ⊢; linarith
    have hThetaPowProductLe : Θ ^ 4 * Θ ^ 4 ≤ Θ ^ 20 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneLeTheta10 (by norm_num)
    have hScaledNSqLeS : 432000 * N ^ 2 ≤ s := by
      have h1 : 432000 * N ^ 2 ≤ 3888000 * Θ ^ 4 := by linarith
      have h2 : 3888000 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := by
        have : (0 : ℝ) ≤ Θ ^ 4 := by positivity
        nlinarith
      linarith
    have hGAddTwoLeTwiceG : 1 * G + 2 ≤ 2 * G := by nlinarith
    calc N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹))
        ≤ N * G + 2000 * N * (N * (2 * G)) * (6 * s) := by
          have hB : 2000 * N * (N * (1 * G + 2)) ≤ 2000 * N * (N * (2 * G)) := by
            have h0 : 0 ≤ 2000 * N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGAddTwoLeTwiceG (by positivity)) h0
          have e1 : N * (1 * G) = N * G := by ring
          exact add_le_add (le_of_eq e1) (mul_le_mul hB hL hLNonneg5 (by positivity))
      _ = N * G + 24000 * (N ^ 2) * G * s := by ring
      _ ≤ G ^ 2 := by
          have hThetaLeG2 : Θ ^ 20 ≤ G := hThetaTwentyForty.trans (hT.trans hTLeG)
          have hNLeHalfG : N ≤ G / 2 := by linarith
          have hNGLe2 : N * G ≤ G ^ 2 / 2 := by
            calc N * G ≤ (G / 2) * G := mul_le_mul_of_nonneg_right hNLeHalfG hGPos8.le
              _ = G ^ 2 / 2 := by ring
          have hm : 24000 * N ^ 2 * G * s ≤ G ^ 2 / 2 := by
            have hScaledNSqLeHalfS : 24000 * N ^ 2 ≤ s / 2 := by linarith
            have : 24000 * N ^ 2 * s ≤ s * s / 2 := by
              calc 24000 * N ^ 2 * s ≤ (s / 2) * s := mul_le_mul_of_nonneg_right hScaledNSqLeHalfS hs0.le
                _ = s * s / 2 := by ring
            calc 24000 * N ^ 2 * G * s = (24000 * N ^ 2 * s) * G := by ring
              _ ≤ (s * s / 2) * G := mul_le_mul_of_nonneg_right this hGPos8.le
              _ = G ^ 2 / 2 := by rw [hss]; ring
          linarith
  ·
    have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg hTPos4.le, ← Real.sqrt_eq_rpow]
    set t := Real.sqrt T with htDef2
    have hTMulSelf : t * t = T := Real.mul_self_sqrt hTPos4.le
    have ht : Θ ^ 20 ≤ t := hsq T hT
    have hTPos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hThetaPowTwentyNonneg : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    have hTwentyNLe : 20 * N ≤ t := by linarith
    refine le_trans ?_ h1
    rw [h2]
    calc 20 * N * (1 * T⁻¹) = 20 * N / T := by ring
      _ ≤ t / T := div_le_div_of_nonneg_right hTwentyNLe hTPos4.le
      _ = t⁻¹ := by rw [← hTMulSelf, div_mul_eq_div_div, div_self hTPos.ne', one_div]


theorem family_stack_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : CoordIndex2 κ m → ℕ → ℝ → ℝ≥0} (J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (a α)) {Θ : ℝ} (hΘ : 100 ≤ Θ)
    (hT : Θ ^ 40 ≤ sc.T) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (B : SampleDomain → ResidueBox (κ := κ) Q) (hB : Uniform2 B) :
    w.PathApproximation ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y B) (sc.G ^ 2) (sc.G ^ 2) (PrimePowerApproximation.lowDigitSum sc 4) := by
  classical
  have hBc := (nondegenerate_family_iff (E := fun α ω => B ω α)).1 hB
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  have hGPos8 : 0 < sc.G := by linarith
  have hcard : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by simp [CoordIndex2]
  set N : ℝ := ((Fintype.card (CoordIndex2 κ m) + 1 : ℕ) : ℝ) with hNEq3
  have hN1 : 1 ≤ N := by rw [hNEq3]; exact_mod_cast Nat.le_add_left 1 _
  have hN : N ≤ 3 * Θ ^ 2 := by
    rw [hNEq3, hcard]; push_cast
    have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    nlinarith
  obtain ⟨h1, h2, h3⟩ := numeric_scale_bounds hΘ hT hTLeG hN1 hN
  have hA1 : (1 : ℝ) ≤ 2 * (N * (1 * sc.G + 2)) := by nlinarith
  have hOneLeLogArg : 1 ≤ 2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹) := by
    rw [one_mul (sc.T⁻¹), div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have hLNonneg5 := Real.log_nonneg hOneLeLogArg
  have hSumNonneg : 0 ≤ N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)) := by positivity
  have hNGLe2 : N * (1 * sc.G + 2) ≤ sc.G ^ 2 := by linarith
  have hNLeG2 : N ≤ sc.G := by
    have : N * sc.G ≤ sc.G * sc.G := by nlinarith
    exact le_of_mul_le_mul_right this hGPos8
  have hNBound20 : N ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by linarith) hNLeG2 3
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos4]; linarith)
  have hΛ : 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹))) / 1 ^ 3 ≤ sc.ω.Λ := by
    rw [one_pow, div_one]
    calc 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
          Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)))
        ≤ 8 * sc.G ^ 2 * sc.G ^ 3 * sc.G ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hNGLe2 (by norm_num)) hNBound20 (by positivity)
            (by positivity)) h2 hSumNonneg (by positivity)
      _ = 8 * sc.G ^ 7 := by ring
      _ ≤ sc.G ^ 13 * sc.G ^ 7 := by
          have : (8 : ℝ) ≤ sc.G ^ 13 := le_trans (by linarith) (le_self_pow₀ hOneLeG (by norm_num))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = sc.G ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_left₀ hGPos8.le (le_div_self hGPos8.le sc.tPowInvPos he1) 20
      _ ≤ sc.ω.Λ := sc.lambdaLe
  have hx := ZetaTheory.WeightedPathApproximation.pathApproximation_weighted_sum (fun α => (J α).Y fun o => B o α) (fun _ => (1 : ℝ≥0)) 1 le_rfl
    (fun _ => le_rfl) sc.ω hOneLeG (inv_pos.2 hTPos4)
    (by rw [NNReal.coe_one, one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
    (fun α => (J α).mean _ (hBc.1 α))
    (fun α => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (hBc.1 α)
      exact ⟨y, hy, hd.trans (sc.power_bound.trans_eq (one_div _))⟩)
    (by simp only [NNReal.coe_one]; exact hΛ)
  simp only [NNReal.coe_one] at hx
  have hpi : (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y B =
      coneSum Finset.univ fun α => (1 : ℝ≥0) • (J α).Y fun o => B o α := by
    simp only [one_smul]; rfl
  rw [hpi]
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨y, hy.mono h1 h2, hd.trans h3⟩

theorem exists_window_stack_filter (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : InfiniteDepthScaling, ScaleBounds7 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], isModuliDominated ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q' α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ B : SampleDomain → ResidueBox (κ := κ) Q', Uniform2 B →
      (∃ R Control e : ℝ, w.PathApproximation ((windowFamily (κ := κ) ϖ R' K).Y B) R Control e ∧ R ≤ sc.G ^ 64 ∧ Control ≤ sc.G ^ 64 ∧ e ≤ PrimePowerApproximation.lowDigitSum sc 4) ∧
      (∃ R Control e : ℝ, w.PathApproximation ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y B) R Control e ∧ R ≤ sc.G ^ 2 ∧ Control ≤ sc.G ^ 2 ∧ e ≤ PrimePowerApproximation.lowDigitSum sc 4) ∧
      norm2 ((windowFamily (κ := κ) ϖ R' K).Y B) ≤ Θ ^ C ∧ norm2 ((StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData).Y B) ≤ Θ ^ C := by
  obtain ⟨exponent, hcx⟩ := TruncatedFilterArithmetic.exists_truncated_moduli_filter
  refine ⟨6, exponent + 42, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS R' hR1 hSqBound sc' hEPrime hω hT hG hn Q' _ hQ hQAux K J' B hB
  have hESpec := hE.prime_power_scale_of_bounds
  have hΘ := hS.theta_ge_hundred
  have hOneLeTheta10 : (1 : ℝ) ≤ Θ := by linarith
  have hMLeTheta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.mLeR).trans hS.r_le
  have hThetaPowLeT : ∀ k, k ≤ exponent + 42 → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneLeTheta10 hk).trans hS.baseLe2
  obtain ⟨⟨⟨-, -⟩, hK, hExpLeT, hExpAux, -⟩, -, -, -⟩ := hE
  have hHundredLeT2 : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTSqLeTPow : sc.T ^ 2 ≤ sc.T ^ (exponent + 42) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := hTSqLeTPow.trans hExpAux
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos.le; positivity)
  have hExpIndexLeT : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hExpLeT
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ logTwoSteps).trans hS.indexLe
    exact mul_le_mul_of_nonneg_right this g.etaPos.le
  have hTPrimeLeVarpi : sc'.T ≤ ϖ := by
    rw [hT, hS.varpiEq]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have hVarpiLeBetaTPrime : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.varpiEq]
    have hBetaNonneg : 0 ≤ g.β := g.betaPos.le
    nlinarith
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hx := hcx w sc' g (hEPrime.mono (by omega)) Θ hΘ (by rw [hT]; exact hThetaPowLeT exponent (by omega)) κ m hS.one_le_m3 hMLeTheta
    hS.kappaLe ϖ R' hTPrimeLeVarpi hVarpiLeBetaTPrime (by rw [hG]; exact hR1) (by rw [hG]; exact hSqBound) Q'
    (by rw [hT]; exact hQ.mono (pow_le_pow_right₀ hOneLeBetaT (by omega))) (by rw [hT]; exact hQAux) _ K B hB
  have hLowDigitSumEq : PrimePowerApproximation.lowDigitSum sc' 4 = PrimePowerApproximation.lowDigitSum sc 4 := by unfold PrimePowerApproximation.lowDigitSum; rw [hT]
  rw [hG, hLowDigitSumEq] at hx
  have hp := family_stack_bound J' hΘ (hThetaPowLeT 40 (by omega)) hS.kappaLe hMLeTheta B hB
  have hxn := WindowStackBounds.window_family_stack_bound hS hEPrime.prime_power_scale_of_bounds hn (by rw [hT] at hTPrimeLeVarpi; linarith) R' K B hB
  have hpn := WindowIndicatorFamilies.window_family_transfer_bound hESpec hS J' B hB
  exact ⟨⟨_, _, _, hx, le_rfl, le_rfl, le_rfl⟩, ⟨_, _, _, hp, le_rfl, le_rfl, le_rfl⟩, hxn,
    hpn.trans (pow_le_pow_right₀ hOneLeTheta10 (by norm_num))⟩

end ZetaTheory.Filter.WindowFamilyStackFilter
