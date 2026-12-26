/- Reading edition
Shows that under a band approximant hypothesis and admissible local data, every band block
weight profile admits approximations modulo any Q of suitable logarithmic size.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.B.BoundedStepLogarithmicBands
public import P.Zeta.P.ParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.BandApproximants

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.Base

theorem within_bounds_of_log_two_div_le {η : ℝ} {m i kl logTwoSteps : ℕ} (hη : 0 < η) (hm : 1 ≤ m) (hKTwoLower : Real.log 2 / η ≤ logTwoSteps) :
    (bandBlockWeight η m i).withinBounds m (-(kl : ℤ)) logTwoSteps := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [bandBlockWeight, DefectVanishesOn.shiftedRampWeight]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h1 : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have h2 := div_le_div_of_nonneg_right (by linarith : (i : ℝ) + j ≤ i + j') hm0.le
      linarith
    · exact le_rfl
  · intro j k
    simp only [bandBlockWeight, DefectVanishesOn.shiftedRampWeight]
    split_ifs
    · rw [Real.toNNReal_le_one]
      have : 0 ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · intro j k hj
    simp only [bandBlockWeight, DefectVanishesOn.shiftedRampWeight]
    split_ifs
    · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hm0]
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ i := by positivity
      linarith
    · rfl
  · intro j k hjk
    have hb : DefectVanishesOn.insideCentralWindow η k := by
      by_contra hb
      exact hjk (by simp [bandBlockWeight, hb])
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have hkNonneg : (0 : ℤ) ≤ k := by
        by_contra hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      omega
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have hkLtLog : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have h7 : (k : ℝ) < ((logTwoSteps : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7

theorem exists_band_approximation (hH : ZeroEstimates.BandApproximantExists) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (C : ℕ) (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ),
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.VanishingWeights sc Q ((bandBlockWeight η m i).toBoundedStep h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨max (2 * cF) 1, fun c hc => ?_⟩
  intro C B x w sc h η ε Θ m κ kl logTwoSteps N R hS Q _ hQ h3 hBound i
  have hTwiceCFLeC : 2 * cF ≤ c := le_trans (le_max_left _ _) hc
  have hcF : cF ≤ c := by omega
  have hSProp := hS.scale9
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hSProp.hPowLeH
  have hhPos : 0 < h := hS.hh
  have hOneLeHT : 1 ≤ h * sc.T := by nlinarith
  have hEtaPos : 0 < η := hS.hη
  have hEtaLe : η ≤ 1 / 50 := hS.eta_le_one_div_fifty
  have hOneLeY : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.weightSum3]; norm_num)
    have h1 := (sc.bounded2 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ hOneLeHT) hSProp.lamLower
    linarith [h1.1, h1.2]
  have hDataEq : WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hhPos hEtaPos hEtaLe (-(kl : ℤ)) (logTwoSteps : ℤ) = hS.baseGridPoint := by
    simp only [WideScaleApproximationBounds.baseGridPoint, baseGrid2, WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid]
    congr 1
    · push_cast
      ring_nf
    · first
        | omega
        | (rw [show ((logTwoSteps : ℤ) - -(kl : ℤ)) = ((kl + logTwoSteps : ℕ) : ℤ) by push_cast; ring]
           exact Int.toNat_natCast _)
  have hBetaLeH : hS.baseGridPoint.β ≤ h := by
    simp only [WideScaleApproximationBounds.baseGridPoint, baseGrid2]
    have hKlEtaNonneg : (0 : ℝ) ≤ kl * η := by positivity
    have : Real.exp (-(kl * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hBetaPos : 0 < hS.baseGridPoint.β := hS.baseGridPoint.betaPos
  have hKTwoLower : Real.log 2 / η ≤ logTwoSteps := by rw [hS.hKTwoEq]; exact Nat.le_ceil _
  obtain ⟨hIs, hle, hSubProp, -⟩ := WeightedStepFiberCompatibility.GridBandApproximation.bounded_step_band_properties (bandBlockWeight η m i) (within_bounds_of_log_two_div_le hEtaPos hS.m_pos hKTwoLower)
    hhPos hEtaPos hEtaLe
  rw [hDataEq] at hSubProp
  have hDegValid : IsDecreasingProfile sc.n ((bandBlockWeight η m i).toBoundedStep h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hS.mLeN hj)⟩
  have hBetaTNonneg : 0 ≤ hS.baseGridPoint.β * sc.T := by positivity
  have hB : (hS.baseGridPoint.β * sc.T) ^ cF ≤ (h * sc.T) ^ cF :=
    pow_le_pow_left₀ hBetaTNonneg (mul_le_mul_of_nonneg_right hBetaLeH (by linarith)) cF
  have hG : (hS.baseGridPoint.β * sc.T) ^ cF ≤ sc.G := by
    rcases le_total (hS.baseGridPoint.β * sc.T) 1 with hBetaTLeOne | hOneLe15
    · exact le_trans (pow_le_one₀ hBetaTNonneg hBetaTLeOne) (le_trans (one_le_pow₀ hOneLeHT) hSProp.scaleCondition)
    · exact le_trans (pow_le_pow_right₀ hOneLe15 hcF) hS.hInput3
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have hQPos : (0 : ℝ) < Q := by linarith
  have hYPowPos : 0 < sc.Y ^ sc.n := by positivity
  have hA : (sc.Y ^ sc.n) ^ 3 ≤ (Q : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) hQPos, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hSqLeQ : ((hS.baseGridPoint.β * sc.T) ^ cF) ^ 2 ≤ (Q : ℝ) := by
    calc ((hS.baseGridPoint.β * sc.T) ^ cF) ^ 2 ≤ ((h * sc.T) ^ cF) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ = (h * sc.T) ^ (2 * cF) := by rw [← pow_mul, Nat.mul_comm cF 2]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT hTwiceCFLeC
      _ ≤ Q := hQ
  have hProdLeQ : sc.Y ^ sc.n * (hS.baseGridPoint.β * sc.T) ^ cF ≤ Q := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hQPos.le ?_
    calc (sc.Y ^ sc.n * (hS.baseGridPoint.β * sc.T) ^ cF) ^ 6
        = ((sc.Y ^ sc.n) ^ 3) ^ 2 * (((hS.baseGridPoint.β * sc.T) ^ cF) ^ 2) ^ 3 := by ring
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) (pow_le_pow_left₀ (by positivity) hSqLeQ 3)
          (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 5 := by ring
      _ ≤ (Q : ℝ) ^ 6 := pow_le_pow_right₀ hOneLeQ (by norm_num)
  have hLogQLeT : Real.log Q ≤ sc.T := by
    refine le_trans hBound ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc hS.baseGridPoint (Full2.SaturationEstimates.RampProfileFacts.wide_scale_parameters_antitone hcF hS.wide) hG hSProp.eEq hS.hGridInvBetaLeTau _ Q hDegValid hSubProp hle
    hProdLeQ hLogQLeT

end ZetaTheory.Base.BandApproximants
