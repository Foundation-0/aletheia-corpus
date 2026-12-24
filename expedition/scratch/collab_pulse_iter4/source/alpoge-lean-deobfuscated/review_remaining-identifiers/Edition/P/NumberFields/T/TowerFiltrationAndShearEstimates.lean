/- Reading edition
Combines tower point and stage estimates to derive a local filtration lower bound,
controls accumulated scaling errors and establishes the small shear displacement
reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace TowerEstimate

theorem pow_twenty_one_le_sqrt_two_pow {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end TowerEstimate

open TowerEstimate in
theorem tower_estimate_assembly_reduction : frobeniusStageReduction := by
  intro hBaseTransfer hTransfer hFiltration hFourthInput hStageReduce hSecondary A n ι _ _ K dep τ
    hN hS R q m hG
  unfold HasLocalFiltrationLowerBound
  intro y e hyMem he hNorm
  have hML : TowerSandwichLaws K := hFiltration K hN
  obtain ⟨hOffSpec, -, -⟩ := hFourthInput K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := hOffSpec
  have hThetaBound : K.S.HasIndependentInvariantApprox R.I (g • y) (2 * (norm2 y.centerByFirstMoment + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (hBaseTransfer K.S R.F).sym R.I g y e (10 * K.π) _ 1 hNorm
      (hStageReduce K dep τ hN hS R q m g hoff)
  obtain ⟨hDepthPow, hDepthSecond, hDepthThird⟩ := hN.depth
  have hTransDist : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast hDepthPow
  have hTwoPowJZeroLe : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast hDepthSecond
  have hJZeroLeQSq : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hDepthThird
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := pow_twenty_one_le_sqrt_two_pow hN.qpow_pos.le hTransDist
  have hs0 : 0 < √2 ^ K.j₀ := (hN.prime_pow_real_pos 21).trans_le hs
  have hMove := hML.mv g y hyMem.1
  have hMovedSandwich : K.TowerSandwichBounds (g • y) := hMove.2.2.2.2 hyMem
  have hY : 0 ≤ norm2 y.centerByFirstMoment := normOf_nonneg _
  have hδ : 0 ≤ 2 * (norm2 y.centerByFirstMoment + e) := by positivity
  have hScaledRhoLe : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.depth5 := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.Q_lower_bound; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (hDepthSecond.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num))
      _ ≤ K.S.depth5 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_one_le_and_coe
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.D_pos2.le (one_le_mul_of_one_le_of_one_le (hN.one_le_lam_pow 10) hρ)
  have hSizeLogCostLe : K.S.sizeLogCost ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.sizeLogCost.trans (div_le_self hN.j_pos.le (hN.one_le_lam_pow 60))).trans hN.low.2.2.1).trans hX
  have hSizeLogCostNonneg : 0 ≤ K.S.sizeLogCost := by
    have := K.S.additionLawsExistIff.nonneg
    unfold IntervalDimensionModel.sizeLogCost
    positivity
  have hScaledCostLe : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.sizeLogCost) ≤ K.S.Db := by
    have hRhoTermNonneg : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.D_pos2.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.prime_pow_real_pos 42]) (hN.hundred_mul_pow_le_pow (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.sizeLogCost)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul hTwoPowJZeroLe (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 hRhoTermNonneg
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.Db := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.levelBounds3 < K.S.card := by
    apply hN.lt_card_of_le
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.hundred_mul_pow_le_pow (i := 2) (j := 10) (by norm_num)
      have a2 := hN.hundred_mul_pow_le_pow (i := 10) (j := 60) (by norm_num)
      have a3 := hN.one_le_lam_pow 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.levelBounds3 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.exceptionalPrimeBound_le_mu hN.levelBounds3.1 (by positivity)
    have hScaledLower := mul_le_mul_of_nonneg_right e1 hN.mu_nonneg
    linarith [hN.one_le_mu]
  have ha0 : 0 ≤ K.invLogPow 11 * K.J := mul_nonneg (hN.errorBound_pos 11).le hN.j_pos.le
  have hLamTermNonneg : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.prime_pow_real_pos 10).le hN.eventually_lam_pos.le) hN.j_pos.le
  have ha' : 0 ≤ K.invLogPow 60 * K.J := mul_nonneg (hN.errorBound_pos 60).le hN.j_pos.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_pos.le (hN.prime_pow_real_pos 60).le
  have main := hTransfer K.S R.I _ _ _ _ _ _ (hSecondary K dep τ hN hS R q m hG) ha0 hLamTermNonneg ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (norm2 y.centerByFirstMoment + e)) e _
    hMovedSandwich hScaledRhoLe hScaledCostLe hThetaBound hδ he hcard
  simp only [hMove.2.1] at main
  have hvol : (A.bracket2 q).relativeVolume (R.point2 q m) = 0 :=
    ((A.bracket2 q).centeredLift_bounds ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have hMovedVolZero : (A.bracket2 q).relativeVolume (g • R.point2 q m) = 0 := (A.height_smul_origin_fixed q g _).1.trans hvol
  have hFiltrationInvariant : A.localFiltrationValue q (g • R.point2 q m) (g • y) = A.localFiltrationValue q (R.point2 q m) y :=
    (K.S.additionLawsExistIff.twist.inv q g (R.point2 q m)).2 y hyMem.1
  have hTwistAtMovedY := (K.S.additionLawsExistIff.twist.distBound2 q (g • R.point2 q m) (R.point2 q m) hMovedVolZero hvol).2.1 (g • y)
  rw [hMove.2.1, hFiltrationInvariant] at hTwistAtMovedY
  have hLogBound28 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hMLogQLeL : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.xs2.1])
  have hScaledLEq : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.invLogPow 11 * K.J := by
    have h1 := ValueContext.Admissible6.L_mul_invLogPow (K := K) 0
    have h2 := hN.Q_pow_mul_invLogPow (a := 2) (i := 11) (j := 13) rfl
    rw [ValueContext.Admissible6.invLogPow_zero] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.invLogPow 13) * K.J := by rw [h1]; ring
      _ = 2 * K.invLogPow 11 * K.J := by rw [h2]
  have hLogDistLe : Real.log (q : ℕ) * (norm2 y.centerByFirstMoment * dist (g • R.point2 q m) (R.point2 q m)) ≤
      2 * K.invLogPow 11 * K.J * norm2 y.centerByFirstMoment :=
    calc Real.log (q : ℕ) * (norm2 y.centerByFirstMoment * dist (g • R.point2 q m) (R.point2 q m))
        ≤ Real.log (q : ℕ) * (norm2 y.centerByFirstMoment * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) hLogBound28
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm2 y.centerByFirstMoment := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * norm2 y.centerByFirstMoment :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMLogQLeL
            (mul_nonneg (by positivity) hN.eventually_lam_pos.le)) hY
      _ = 2 * K.invLogPow 11 * K.J * norm2 y.centerByFirstMoment := by rw [hScaledLEq]
  have s1 : -A.localFiltrationValue q (R.point2 q m) y ≤
      -A.localFiltrationValue q (R.point2 q m) (g • y) + 2 * K.invLogPow 11 * K.J * norm2 y.centerByFirstMoment := by
    have := (abs_le.1 hTwistAtMovedY).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with hsDef2
  have hJY : 0 ≤ K.J * norm2 y.centerByFirstMoment := mul_nonneg hN.j_pos.le hY
  have c0 : P / s ≤ K.invLogPow 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left hLamTermNonneg (hN.prime_pow_real_pos 21) hs
      _ = K.invLogPow 11 * K.J := by
          rw [hP, ValueContext.Admissible6.invLogPow_eq]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.invLogPow 60 * K.J) * norm2 y.centerByFirstMoment ≤ K.invLogPow 11 * K.J * norm2 y.centerByFirstMoment := by
    have g1 : (K.j₀ : ℝ) * K.invLogPow 60 ≤ K.invLogPow 11 :=
      calc (K.j₀ : ℝ) * K.invLogPow 60 ≤ (K.Q : ℝ) ^ 2 * K.invLogPow 60 :=
            mul_le_mul_of_nonneg_right hJZeroLeQSq (hN.errorBound_pos 60).le
        _ = K.invLogPow 58 := hN.Q_pow_mul_invLogPow rfl
        _ ≤ K.invLogPow 11 := hN.errorBound_antitone (by norm_num)
    calc (K.j₀ : ℝ) * (K.invLogPow 60 * K.J) * norm2 y.centerByFirstMoment = ((K.j₀ : ℝ) * K.invLogPow 60) * (K.J * norm2 y.centerByFirstMoment) := by
          ring
      _ ≤ K.invLogPow 11 * (K.J * norm2 y.centerByFirstMoment) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.invLogPow 11 * K.J * norm2 y.centerByFirstMoment := by ring
  have c2 : P * (2 * (2 * (norm2 y.centerByFirstMoment + e)) / s + 2 * (e + K.S.translateWitt)) =
      4 * (P / s) * norm2 y.centerByFirstMoment + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.translateWitt) := by ring
  have hScaledNormLe : 4 * (P / s) * norm2 y.centerByFirstMoment ≤ 4 * (K.invLogPow 11 * K.J) * norm2 y.centerByFirstMoment :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have hInvLogPowMulJLeP : K.invLogPow 11 * K.J ≤ P := by
    rw [hP, ValueContext.Admissible6.invLogPow_eq, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.eventually_lam_pos.le hN.j_pos.le) (hN.one_le_lam_pow 11)).trans
      (by nlinarith [hN.one_le_lam_pow 10, mul_pos hN.eventually_lam_pos hN.j_pos])
  have hErrorTermLe : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have hPowerComparison := hN.hundred_mul_pow_le_pow (i := 10) (j := 11) (by norm_num)
    have hHundredPLe : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right hPowerComparison (mul_nonneg hN.eventually_lam_pos.le hN.j_pos.le)
      linarith
    linarith
  have hPTranslateLe : P * K.S.translateWitt ≤ K.invLogPow 50 * K.J :=
    calc P * K.S.translateWitt ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 hLamTermNonneg
      _ = K.invLogPow 50 * K.J := by
          rw [hP, ValueContext.Admissible6.invLogPow_eq]
          field_simp
  have hEightScaledNormLe : 8 * (K.invLogPow 11 * K.J) * norm2 y.centerByFirstMoment ≤ K.invLogPow 10 * K.J * norm2 y.centerByFirstMoment := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (i := 10) (j := 11) (by norm_num)) hN.j_pos.le
    linarith [ha0]
  have hErrorSumLe : 2 * (K.invLogPow 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.invLogPow 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.invLogPow 60 * K.J := by
      rw [ValueContext.Admissible6.invLogPow_eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.j_pos.le hN.eventually_one_le_lam)
        (hN.prime_pow_real_pos 60).le
    have f2 : K.invLogPow 50 * K.J ≤ K.invLogPow 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.j_pos.le
    have hInvLogPowSixtyLe : K.invLogPow 60 * K.J ≤ K.invLogPow 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.j_pos.le
    have hHundredInvLogPowLe : 100 * (K.invLogPow 41 * K.J) ≤ K.invLogPow 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (by norm_num)) hN.j_pos.le
    have hInvLogPowMulJNonneg : 0 ≤ K.invLogPow 41 * K.J := mul_nonneg (hN.errorBound_pos 41).le hN.j_pos.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, hScaledNormLe, hErrorTermLe, hPTranslateLe, hEightScaledNormLe, hErrorSumLe]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

section
variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n}

private theorem weighted_error_le_affine_height_margin (h : K.Admissible6) {ℓ N X₀ rootTerm : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (hEllLeL : ℓ ≤ K.L) (hXNonneg17 : 0 ≤ X₀) (hLXLe : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (hRootTermNonneg : 0 ≤ rootTerm) (hRootTermLe : rootTerm ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50)) + 1) ≤
      N * ((K.invLogPow 9 - 2 * K.invLogPow 10) * K.lam * K.J) := by
  have hIndexJ := h.j_pos
  have hLamBound := h.eventually_lam_pos
  have hQ := h.qpow_pos
  have hL := h.L_pos
  have hNNonneg : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg hNNonneg (mul_nonneg hLamBound.le hIndexJ.le)
  have hQPow8InvLog : (K.Q : ℝ) ^ 8 * K.invLogPow 50 = K.invLogPow 42 :=
    h.Q_pow_mul_invLogPow (a := 8) (i := 42) (j := 50) (by norm_num)
  have hPowEq46 : (K.Q : ℝ) ^ 31 * K.invLogPow 73 = K.invLogPow 42 :=
    h.Q_pow_mul_invLogPow (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.invLogPow 60 = K.invLogPow 73 * K.J := ValueContext.Admissible6.L_mul_invLogPow 60
  have b₁ : ℓ * (N * K.invLogPow 50 * X₀) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right hEllLeL hXNonneg17).trans hLXLe
    calc ℓ * (N * K.invLogPow 50 * X₀) = (N * K.invLogPow 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.invLogPow 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hNNonneg (h.errorBound_pos 50).le)
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) / 2 := by rw [← hQPow8InvLog]; ring
  have b₂ : ℓ * (K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50))) ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hInvLogLe : K.invLogPow 50 ≤ K.lam := (h.errorBound_antitone (Nat.zero_le 50)).trans_eq ValueContext.Admissible6.invLogPow_zero
    have hSumLe2 : rootTerm + 2 * (N * K.invLogPow 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left hInvLogLe hNNonneg
      linarith
    have hQAddTwoLe : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.hundred_mul_pow_le_pow (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.one_le_Q2]
    have hErrSixty := (h.errorBound_pos 60).le
    have hErrorSeventyThree := (h.errorBound_pos 73).le
    calc ℓ * (K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50)))
        ≤ K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul hEllLeL (mul_le_mul_of_nonneg_left hSumLe2 hErrSixty)
            (mul_nonneg hErrSixty (add_nonneg hRootTermNonneg
              (mul_nonneg zero_le_two (mul_nonneg hNNonneg (h.errorBound_pos 50).le)))) hL.le
      _ = (K.invLogPow 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.invLogPow 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.invLogPow 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.invLogPow 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQAddTwoLe hErrorSeventyThree) hP
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by rw [← hPowEq46]; ring
  have b₃ : ℓ ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := by
    have hLLeJ : K.L ≤ K.J := div_le_self hIndexJ.le (h.one_le_lam_pow 13)
    have h1 : 1 ≤ K.invLogPow 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.one_le_invLogPow (by norm_num)) hN) h.eventually_one_le_lam
    calc ℓ ≤ K.J := hEllLeL.trans hLLeJ
      _ ≤ (K.invLogPow 42 * N * K.lam) * K.J := le_mul_of_one_le_left hIndexJ.le h1
      _ = K.invLogPow 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.invLogPow 10 + 3 * K.invLogPow 42 ≤ K.invLogPow 9 := by
    have c₁ := h.hundred_mul_invLogPow_le (i := 9) (j := 10) (by norm_num)
    have c₂ := h.hundred_mul_invLogPow_le (i := 41) (j := 42) (by norm_num)
    have c₃ := h.errorBound_antitone (i := 9) (j := 41) (by norm_num)
    linarith [h.errorBound_pos 9, h.errorBound_pos 10, h.errorBound_pos 42]
  have hMulLe := mul_le_mul_of_nonneg_right hm hP
  have hProdNonneg : 0 ≤ K.invLogPow 42 * (N * (K.lam * K.J)) := mul_nonneg (h.errorBound_pos 42).le hP
  have hsplit : ℓ * (N * K.invLogPow 50 * X₀ + K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50)) + 1) =
      ℓ * (N * K.invLogPow 50 * X₀) + ℓ * (K.invLogPow 60 * (rootTerm + 2 * (N * K.invLogPow 50))) + ℓ := by ring
  have hgoal : N * ((K.invLogPow 9 - 2 * K.invLogPow 10) * K.lam * K.J) =
      K.invLogPow 9 * (N * (K.lam * K.J)) - 2 * (K.invLogPow 10 * (N * (K.lam * K.J))) := by ring
  have hFinalLe : 2 * (K.invLogPow 10 * (N * (K.lam * K.J))) + 3 * (K.invLogPow 42 * (N * (K.lam * K.J))) ≤
      K.invLogPow 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.invLogPow 10 + 3 * K.invLogPow 42) * (N * (K.lam * K.J)) =
        2 * (K.invLogPow 10 * (N * (K.lam * K.J))) + 3 * (K.invLogPow 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem step_scale_estimate_reduction : expansionLowerBoundReduction := by
  intro initialInput hInitialConsequence initialStep hBaseStage hStageReduction secondConsequence A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have hInputApplied := initialInput K dep τ h hs
  have hConseqApplied := hInitialConsequence K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have hLogBound28 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have hMLogNonneg : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) hLogBound28
  have hEllLeL : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.xs2.1])
  obtain ⟨a, haLower, haUpper, haAux, haSpec⟩ :=
    initialStep K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have hStage10 : K.WittRepresentable R.Z (K.indexedBlockRow (LayeredIndex K dep)) a y (N * K.invLogPow 50) 10 (K.Q ^ 10) :=
    hBaseStage K h (base_proof K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.hCoordFamily.1 hInputApplied.injective8 hInputApplied.kind.2
      haLower haUpper hy
  have hTenPi : K.S.StructuralData R.Z ((10 : ℕ) * K.π) :=
    ((hStageReduction K h).2 R.Z (budget K dep) R.hCoordFamily hInputApplied.card.1).1 (fun α => (hInputApplied.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.hundred_mul_pow_le_pow_nat (i := 10) (j := 59) (by norm_num)
    have h2 := h.one_le_Q_pow 10
    omega
  have dst := (secondConsequence K h R.Z (K.indexedBlockRow (LayeredIndex K dep)) a (initialWeight2 K dep τ) y R.y₀ (N * K.invLogPow 50) (K.invLogPow 60)
    10 100 (K.Q ^ 10) 1 hTenPi hStage10 R.hBaseWitness le_rfl (by norm_num) hc).2.1
  have hSmulY0 := ((A.bracket2 q).inner_le_busemann y ((m : ℝ≥0) • R.y₀)).1
  rw [Filtration2.centerByFirstMoment_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at hSmulY0
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * pairing2 y.centerByFirstMoment R.y₀.centerByFirstMoment) ≤
      Real.log ((q : ℕ) : ℝ) * (A.bracket2 q).b y (R.point2 q m) :=
    mul_le_mul_of_nonneg_left hSmulY0 hLogBound28
  have hXNonneg17 : 0 ≤ weightDist K.S (initialWeight2 K dep τ) 0 := by unfold weightDist; exact Real.sqrt_nonneg _
  have hRootTermNonneg : 0 ≤ weightDist K.S a 0 := by unfold weightDist; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (blockMinGramForm K.S (fun x => (a x : ℝ))
      (fun x => (initialWeight2 K dep τ x : ℝ)) - (N * K.invLogPow 50 * weightDist K.S (initialWeight2 K dep τ) 0 +
        K.invLogPow 60 * (weightDist K.S a 0 + 2 * (N * K.invLogPow 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * pairing2 y.centerByFirstMoment R.y₀.centerByFirstMoment :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) hMLogNonneg
  have hMainBound := weighted_error_le_affine_height_margin h (N := N) (Nat.one_le_cast.2 hN) hMLogNonneg hEllLeL hXNonneg17 hConseqApplied.all hRootTermNonneg haAux
  linarith [haSpec, hI, hb, hMainBound]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem loc_of_finite_family2 {σ : Type} [Finite σ] (Z : σ → IntegerObservable) (hDataZ : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (PrimeCoordinates.Loc.stack hDataZ).comp f

private theorem rename_family_map {σ τ : Type} (g : finiteRenamingGroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IntegerObservable) :
    renameFamily2 g (map_mem2 φ Z) = map_mem2 φ (renameFamily2 g Z) :=
  rfl

theorem small_shear_displacement_reduction : SmallShearDisplacementReduction := by
  intro hInitApp hInput3 hMainApp hScalePeriods A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hEval, -, -, -, -, hCompAux, hComp, -, -, -, -, -, -, -, -, -, -, -, -, hLocal2,
    hInput, -, -, -, -, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨perm, hDegBound, hLocal⟩, hSetup, -⟩ := hScalePeriods K dep τ hN hS R q m hG
  have hInit := hInitApp K dep τ hN hS
  have hInputApp := hInput3 K dep τ hN hS
  have hDataZ : ∀ α, Loc (R.Z α) := R.hCoordFamily.1
  have hπ := hN.piBound2.1
  have hInjPair : SeparatedByPoints (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have hCoordBound : ∀ (β : SignedDigitExpansion dep) (I : K.C), |((y (G.SignedDigitExpansion.slot β) I : ℤ) : ℝ)| *
      Real.exp (budget K dep (.inr (β, true)) + 2 * K.x * K.r + K.hXAux) ≤
        Real.exp (budget K dep (.inr (β, false))) := by
    intro β I
    simp only [budget]
    calc |((y (G.SignedDigitExpansion.slot β) I : ℤ) : ℝ)| * Real.exp (K.hXAux + 2 * K.x * K.r + K.hXAux)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.hXAux + 2 * K.x * K.r + K.hXAux) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.hXAux + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.offset26 := Real.exp_le_exp.2 (by linarith [hN.xs2.1, hN.xs2.2.2.2.1])
  obtain ⟨gamma, hGammaSpec⟩ := ((hMainApp K hN).2 R.Z (budget K dep) R.hCoordFamily hInit.card.1).2.2
    (fun β : SignedDigitExpansion dep => (Sum.inr (β, false) : LayeredIndex K dep)) (fun β => .inr (β, true))
    (fun β => y (G.SignedDigitExpansion.slot β)) hInjPair hCoordBound
  have hW : IsAdapted (renameFamily2 gamma R.Z) (map_mem2 (baseLayerShear K dep y) R.Z) (K.π / 4) := hGammaSpec
  have hAdaptedRename : IsAdapted (renameFamily2 gamma (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : ChainLayerIndex K dep × K.C) (ω : SampleDomain) => map_mem2 (baseLayerShear K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hEval _ _ _ hW fun (x : ChainLayerIndex K dep × K.C) v => v (.inl x.1, x.2)
  have hFunEq : (fun (x : ChainLayerIndex K dep × K.C) (ω : SampleDomain) => map_mem2 (baseLayerShear K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hInputApp.hShearInl3 y _ x.1 x.2
  rw [hFunEq] at hAdaptedRename
  have hDistLe : dist (gamma • R.point2 q m) (R.point2 q m) ≤ m * (3 * K.invLogPow 60) :=
    hSetup gamma (le_trans hAdaptedRename (by linarith))
  refine ⟨perm⁻¹ * gamma * perm, ?_, ?_⟩
  ·
    have hdist : dist ((perm⁻¹ * gamma * perm) • R.point2 q m) (R.point2 q m) ≤
        2 * dist (perm • R.point2 q m) (R.point2 q m) + dist (gamma • R.point2 q m) (R.point2 q m) := by
      calc dist ((perm⁻¹ * gamma * perm) • R.point2 q m) (R.point2 q m)
          = dist (gamma • perm • R.point2 q m) (perm • R.point2 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul perm, smul_inv_smul]
        _ ≤ dist (gamma • perm • R.point2 q m) (gamma • R.point2 q m) + dist (gamma • R.point2 q m) (R.point2 q m) +
            dist (R.point2 q m) (perm • R.point2 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (perm • R.point2 q m) (R.point2 q m) + dist (gamma • R.point2 q m) (R.point2 q m) := by
            rw [_root_.dist_smul, dist_comm (R.point2 q m)]; ring
    have hLogBound28 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hMLogLe : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.xs2.1])
    have hIndexJ := hN.j_pos
    have hLQLam : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.invLogPow 11 * K.J := by
      have h1 : K.L * K.invLogPow 0 = K.invLogPow 13 * K.J := ValueContext.Admissible6.L_mul_invLogPow 0
      have h2 : (K.Q : ℝ) ^ 2 * K.invLogPow 13 = K.invLogPow 11 := hN.Q_pow_mul_invLogPow rfl
      rw [ValueContext.Admissible6.invLogPow_zero] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.invLogPow 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEq46 : K.L * K.invLogPow 60 = K.invLogPow 73 * K.J := ValueContext.Admissible6.L_mul_invLogPow 60
    have hErrorSeventyThree : K.invLogPow 73 ≤ K.invLogPow 11 := hN.errorBound_antitone (by norm_num)
    have hHundredLe : 100 * K.invLogPow 11 ≤ K.invLogPow 10 := hN.hundred_mul_invLogPow_le (by norm_num)
    have hInvLogPos := hN.errorBound_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.qpow_pos.le 2) hN.eventually_lam_pos.le))
        (mul_nonneg (by norm_num) (hN.errorBound_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((perm⁻¹ * gamma * perm) • R.point2 q m) (R.point2 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.invLogPow 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hLogBound28
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.invLogPow 60) := mul_le_mul_of_nonneg_right hMLogLe hB
      _ = (4 * K.invLogPow 11 + 3 * K.invLogPow 73) * K.J := by
          linear_combination 4 * hLQLam + 3 * hPowEq46
      _ ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hIndexJ.le
  ·
    have hAdaptedPerm : IsAdapted (renameFamily2 perm R.F) (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
        hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2))
        (K.π / 4) :=
      hEval _ _ _ hDegBound fun (x : IsPlaneNorm dep × K.C) v => v (base_proof K dep τ x.1, x.2)
    have hLocPerm : ∀ x, Loc (renameFamily2 perm R.F x) := fun x => (hDataZ _).rename2 perm
    have hLocAll : ∀ x : IsPlaneNorm dep × K.C, Loc (fun ω : SampleDomain =>
        hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2)) :=
      fun x => loc_of_finite_family2 R.Z hDataZ fun v =>
        hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) v (base_proof K dep τ x.1, x.2)
    have E2 := hCompAux _ _ _ gamma hLocPerm hLocAll hAdaptedPerm
    have hAdaptedGamma : IsAdapted (renameFamily2 gamma (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
          hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2)))
        (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
          hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (baseLayerShear K dep y fun α => R.Z α ω)
            (base_proof K dep τ x.1, x.2)) (K.π / 4) :=
      hEval _ _ _ hW fun (x : IsPlaneNorm dep × K.C) v =>
        hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) v (base_proof K dep τ x.1, x.2)
    have hFunEqPerm : (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
          hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (baseLayerShear K dep y fun α => R.Z α ω)
            (base_proof K dep τ x.1, x.2)) =
        map_mem2 (pairedCoordinateShear K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * scaledCeiling K τ l))
          (fun (x : IsPlaneNorm dep × K.C) (ω : SampleDomain) =>
            hSumEstimate4 (chainPowerSum K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (base_proof K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (hInputApp.hShearCompose (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [hFunEqPerm] at hAdaptedGamma
    have E6 := hEval _ _ _ (hLocal2 _ _ _ hAdaptedPerm) fun (x : IsPlaneNorm dep × K.C) v =>
      pairedCoordinateShear K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * scaledCeiling K τ l)) v x
    have T : IsAdapted (renameFamily2 gamma (renameFamily2 perm R.F))
        (map_mem2 (pairedCoordinateShear K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * scaledCeiling K τ l)) (renameFamily2 perm R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      hInput _ _ _ _ _ (hInput _ _ _ _ _ E2 hAdaptedGamma) E6
    have hLocGamma : ∀ x, Loc (renameFamily2 gamma (renameFamily2 perm R.F) x) := fun x => ((hDataZ _).rename2 perm).rename2 gamma
    have hLocScaled : ∀ x, Loc (map_mem2 (pairedCoordinateShear K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * scaledCeiling K τ l))
        (renameFamily2 perm R.F) x) := fun x =>
      loc_of_finite_family2 (renameFamily2 perm R.F) hLocPerm fun v =>
        pairedCoordinateShear K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * scaledCeiling K τ l)) v x
    have E7 := hCompAux _ _ _ perm⁻¹ hLocGamma hLocScaled T
    have hInv : renameFamily2 perm⁻¹ (renameFamily2 perm R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : renameFamily2 (perm⁻¹ * gamma * perm) R.F = renameFamily2 perm⁻¹ (renameFamily2 gamma (renameFamily2 perm R.F)) := by
      rw [hComp, hComp]
    rw [rename_family_map, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
