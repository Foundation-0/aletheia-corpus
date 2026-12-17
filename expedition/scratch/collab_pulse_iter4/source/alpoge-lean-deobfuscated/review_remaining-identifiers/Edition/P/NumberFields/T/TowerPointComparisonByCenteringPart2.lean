/- Reading edition
Combines compatibility of centering with filtration addition and a square root bound for
quadratic errors to establish the tower point comparison reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem box_add_centered_eq_centered_box_add {L : Type*} [CompleteValuedLattice L] (u w : Filtration2 L) : u.centerByFirstMoment ⊞₂ w.centerByFirstMoment = (u ⊞₂ w).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left,
    MetricCone.box_comm, Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

private theorem sqrt_two_mul_le_of_le {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hbNonneg : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem tower_point_comparison_reduction : TowerPointComparisonReduction := by
  intro initialInput hInitialConsequence firstConsequence hStageReduction secondConsequence A n ι _ _ K dep τ hK hS R q m hg ω hω hClosed x hx
  have hR := initialInput K dep τ hK hS
  have hG := hInitialConsequence K dep τ hK hS
  have L := firstConsequence K hK R.F (K.indexedBlockRow (IsPlaneNorm dep))
  have hGradedFam : K.S.StructuralData R.F ((10 : ℕ) * K.π) :=
    ((hStageReduction K hK).2 R.F (budget K dep τ ∘ base_proof K dep τ) R.hFrameFixed2 hR.card.2.2).1
      (fun α => (hR.size (base_proof K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.WittRepresentable R.F (K.indexedBlockRow (IsPlaneNorm dep)) (exceptionRateNNReal K dep τ ω) (R.Θ ω) (K.invLogPow 60) 100 1 := R.thetaProp ω
  have hSmulQ := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have hQPowSumLe : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.hundred_mul_pow_le_pow_nat (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.one_le_Q_pow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hTwoPowLe : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_mul_pow_le_pow_nat (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have hSecondTheta := secondConsequence K hK R.F _ _ _ _ _ _ _ 100 10 _ _ hGradedFam hΘ hSmulQ (by norm_num) (by norm_num) hQPowSumLe
  have hSecondX := secondConsequence K hK R.F _ _ _ _ _ _ _ 10 10 _ _ hGradedFam hx hx (by norm_num) (by norm_num) hTwoPowLe
  have hSecondThetaSelf := secondConsequence K hK R.F _ _ _ _ _ _ _ 100 100 _ _ hGradedFam hΘ hΘ (by norm_num) (by norm_num) q0
  have hWeightBounds : ∀ β : SignedDigitExpansion dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.SignedDigitExpansion.slot β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.SignedDigitExpansion.slot β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have hFirstEstimate := (hG.weighted_bound_le 1 0 (fun β => ω (G.SignedDigitExpansion.slot β)) hWeightBounds).1
  simp only [Nat.cast_one, one_smul, one_mul] at hFirstEstimate
  have hGSpec := hG.hScaledBound14 ω hω
  have hExceptionRate := hG.hExceptionBound2 ω
  have hQ := hK.hundred_le_Q
  have hLamOneLe := hK.eventually_one_le_lam
  have hJPos := hK.j_pos
  have hScaleLPos := hK.L_pos
  have hInvLogPowSixty := (hK.errorBound_antitone (Nat.zero_le 60)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hInvLogPowFifty := (hK.errorBound_antitone (Nat.zero_le 50)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hInvLogPowThirtySeven := (hK.errorBound_antitone (Nat.zero_le 37)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hLamNonneg : 0 ≤ K.lam := hK.eventually_lam_pos.le
  have hLamQSq : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.hundred_mul_pow_le_pow (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg
  have hLamQFourteen : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.hundred_mul_pow_le_pow (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg
  have hLamQ : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hLamNonneg
  have hQPowInvLog : ((K.Q ^ 13 : ℕ) : ℝ) * K.invLogPow 50 = K.invLogPow 37 := by
    rw [Nat.cast_pow]; exact hK.Q_pow_mul_invLogPow rfl
  have hnx : norm2 x.centerByFirstMoment ≤ K.Q * K.lam := by
    have := (abs_le.1 hSecondX.2.2.1).2
    linarith
  have hnt : norm2 (R.Θ ω).centerByFirstMoment ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 hSecondThetaSelf.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 hSecondTheta.1).2
    linarith
  have hdc : dist (R.Θ ω).centerByFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).centerByFirstMoment ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (Filtration2.dist_centerByFirstMoment_le (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass2) _ _).trans hD
  have hCenteredSmul : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).centerByFirstMoment = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment := Filtration2.centerByFirstMoment_smul _ _
  rw [hCenteredSmul] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have hLogQPos : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hMLogLe : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.xs2.1))
  have hLower := hg.lo
  have hLQLam : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.invLogPow 11 * K.J := by
    simp only [ValueContext.L, ValueContext.Admissible6.invLogPow_eq]; field_simp
  have hLQPow : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.Q_pow_thirteen_mul_L
  have hInvLogAnti : K.invLogPow 11 ≤ K.invLogPow 10 := hK.errorBound_antitone (by norm_num)
  have hErrorPosTen := hK.errorBound_pos 10
  have hErrorPosEleven := hK.errorBound_pos 11
  have hThetaNormBound : norm2 (R.Θ ω).centerByFirstMoment ≤ (K.Q : ℝ) ^ 13 * norm2 x.centerByFirstMoment + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : norm2 (R.Θ ω).centerByFirstMoment ≤ dist (R.Θ ω).centerByFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) +
        norm2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) := dist_triangle _ _ _
    rw [MetricCone.normOf_smul, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.towerSpan q m ω) (R.point2 q m) ≤ m * norm2 (R.Θ ω).centerByFirstMoment := by
      unfold boundedProductExpansion.towerSpan boundedProductExpansion.point2
      rw [MetricCone.smul_box]
      refine ((A.bracket2 q).centeredLift_bounds _ _).1.trans_eq ?_
      rw [← box_add_centered_eq_centered_box_add, dist_comm, MetricCone.dist_self_box, Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd hLogQPos.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * norm2 (R.Θ ω).centerByFirstMoment ≤ K.L * norm2 (R.Θ ω).centerByFirstMoment :=
      mul_le_mul_of_nonneg_right hMLogLe (normOf_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_left hThetaNormBound hScaleLPos.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * norm2 x.centerByFirstMoment + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * norm2 x.centerByFirstMoment + 8 / 10 * (K.invLogPow 11 * K.J) := by
      rw [← hLQLam, ← hLQPow]; ring
    have h₅ : K.invLogPow 11 * K.J ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right hInvLogAnti hJPos.le
    have h₆ : 0 ≤ K.invLogPow 11 * K.J := by positivity
    linarith
  ·
    unfold boundedProductExpansion.towerSpan boundedProductExpansion.point2
    rw [MetricCone.smul_box]
    have g1 := K.S.additionLawsExistIff.twist.upperRay q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at g1
    have my : K.HasScaledBounds 1 R.y₀ := R.hBase45.1
    have mΘ : K.HasScaledBounds 1 (R.Θ ω) := (R.thetaProp ω).1
    have g2 := K.S.additionLawsExistIff.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.Q_lower_bound]) _)
    rw [NNReal.coe_natCast] at g2
    have hCastPow : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.mapVector q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      hClosed.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.localPairingDefect q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm2 (R.Θ ω).centerByFirstMoment ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [hCastPow] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * norm2 (R.Θ ω).centerByFirstMoment ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm2 (R.Θ ω).centerByFirstMoment ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := sqrt_two_mul_le_of_le hK.qpow_pos hm1 (normOf_nonneg _) hcd
    have hLScaled : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [ValueContext.L]; field_simp
    have hLScale : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.invLogPow 11 * K.J) := by
      simp only [ValueContext.L, ValueContext.Admissible6.invLogPow_eq]; field_simp
    have hJDivLe : K.J / (K.Q : ℝ) ^ 43 ≤ K.invLogPow 11 * K.J := by
      have h₁ : K.invLogPow 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [ValueContext.Admissible6.invLogPow_eq]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hLamOneLe (by positivity)
      have h₃ : K.invLogPow 43 * K.J ≤ K.invLogPow 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.errorBound_antitone (by norm_num)) hJPos.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12 := by
      have := normOf_nonneg (R.Θ ω).centerByFirstMoment
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.invLogPow 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hMLogLe hS1
      have h₂ : norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hScaleLPos.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hCentered := normOf_nonneg v.centerByFirstMoment
    set cd := A.B.localPairingDefect q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hcEq
    have hLogMulLe : Real.log (q : ℕ) * (norm2 v.centerByFirstMoment * √(2 * cd)) ≤
        norm2 v.centerByFirstMoment * (28 / 10 * (K.invLogPow 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hLogQPos.le hCentered)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hCentered
      calc Real.log (q : ℕ) * (norm2 v.centerByFirstMoment * √(2 * cd))
          = Real.log (q : ℕ) * norm2 v.centerByFirstMoment * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * norm2 v.centerByFirstMoment *
            (m * (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12)) := h₁
        _ = norm2 v.centerByFirstMoment * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := MetricCone.inner_sub_le_norm_mul_dist v.centerByFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).centerByFirstMoment (R.Θ ω).centerByFirstMoment
    rw [hCenteredSmul, MetricCone.inner_smul_right2, cN] at hip
    have hDistLe : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) (R.Θ ω).centerByFirstMoment ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (norm2 v.centerByFirstMoment * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) (R.Θ ω).centerByFirstMoment) ≤
        norm2 v.centerByFirstMoment * (8 / 10 * (K.invLogPow 11 * K.J)) := by
      have h₁ := mul_le_mul hMLogLe (mul_le_mul_of_nonneg_left hDistLe hCentered) (mul_nonneg hCentered dist_nonneg)
        hScaleLPos.le
      calc _ ≤ K.L * (norm2 v.centerByFirstMoment * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = norm2 v.centerByFirstMoment * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [hLQLam]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← hLQPow]; exact mul_le_mul_of_nonneg_right hMLogLe (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hLower (pow_pos hK.qpow_pos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [ValueContext.L]; field_simp
      linarith
    have hJDivPos : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hJPos (pow_pos hK.qpow_pos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hInnerBound := MetricCone.abs_inner_le_norm_mul_norm v.centerByFirstMoment x.centerByFirstMoment
    have hNegBound : -(norm2 v.centerByFirstMoment * (K.invLogPow 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * pairing2 v.centerByFirstMoment x.centerByFirstMoment := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * pairing2 v.centerByFirstMoment x.centerByFirstMoment| ≤
          K.J / (K.Q : ℝ) ^ 47 * (norm2 v.centerByFirstMoment * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hInnerBound.trans (mul_le_mul_of_nonneg_left hnx hCentered)) (abs_nonneg _)
          hJDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (norm2 v.centerByFirstMoment * (K.Q * K.lam)) =
          norm2 v.centerByFirstMoment * (K.invLogPow 46 * K.J) := by
        rw [ValueContext.Admissible6.invLogPow_eq]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * pairing2 v.centerByFirstMoment x.centerByFirstMoment)
      linarith
    have hE : K.invLogPow 46 * K.J + 36 / 10 * (K.invLogPow 11 * K.J) ≤ K.invLogPow 10 * K.J := by
      have h₁ : K.invLogPow 46 * K.J ≤ K.invLogPow 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.errorBound_antitone (by norm_num)) hJPos.le
      have h₂ : 100 * K.invLogPow 11 * K.J ≤ K.invLogPow 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.hundred_mul_invLogPow_le (by norm_num)) hJPos.le
      have h₃ : 0 ≤ K.invLogPow 11 * K.J := by positivity
      linarith
    have hMulE := mul_le_mul_of_nonneg_left hE hCentered
    have hMulG := mul_le_mul_of_nonneg_left g1 hLogQPos.le
    have hMulIp := mul_le_mul_of_nonneg_left hip hu0
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
